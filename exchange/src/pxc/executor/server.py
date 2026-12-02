"""The executor: runs the agreed package each time the client asks, under a standing agreement.

An accepted negotiation is a session: the client may start run 1, 2, ... while the agreement is
accepted, unexpired and under its `max_runs`. The exchange decides that (`open_run` there), so a
closed or expired agreement never gets a new run, and a run never starts once the agreement ends.

Trust model (v1): there is no attestation; the executor vouches for the code it runs. Before the
first run of an agreed package (or when either party calls `prepare` right after acceptance) it
compiles the package's entrypoint to a native executable and audits the compiled code
(`LeanToolkit.build_executable`, `pxc.lean.native`); a package that fails the build or the audit
never runs. Every run then executes that binary, after its digest is checked again, and the run
records the binary's digest (`executable_sha256`). Before every run the executor also checks that

- the caller is the agreement's client (only the client starts runs; either party may then submit
  inputs for the slots its role owns, read the status and fetch its outputs);
- the agreement names this executor (`agreement.executor.executor_id == executor_id`);
- `digest(package)`, recomputed here from the package the exchange serves for the agreed round,
  equals `agreement.package_sha256`;
- every package file lies under `Dovetail/Exchange/Candidates/<provider>/` and the entrypoint is
  one of those files. The files are materialized when the run opens and again right before it
  runs, so edits made to the shared tree in between are overwritten by the agreed bytes.

Inputs never leave the executor. `run_status` and failure reports carry no payload, stdout or
stderr; `get_output` returns only the output slots for the caller's role plus those marked "both".

A run starts as soon as its last input arrives: the executor reports `executing` to the exchange
(the exchange's acceptance of that report is the go-ahead), runs the entrypoint off the event loop,
then reports `completed` with `output_sha256 = digest(outputs)` or `failed`.
"""
from __future__ import annotations

import asyncio
import json
import logging
import sqlite3
from collections.abc import Awaitable, Callable
from pathlib import Path, PurePosixPath
from typing import Any, TypeVar

from mcp.server.mcpserver import MCPServer
from mcp.server.mcpserver.exceptions import ToolError
from pydantic import ValidationError

from pxc.core import capabilities
from pxc.core.auth import BearerAuthMiddleware, TokenStore, require_agent
from pxc.core.clock import Clock, SystemClock
from pxc.core.db import Database
from pxc.core.digest import canonical, digest
from pxc.core.hosting import Mounted
from pxc.core.lean_api import LeanError, LeanToolkit, relative_dir
from pxc.core.mcp_client import ToolCallError
from pxc.core.models import NEG_ID, Agreement, ExecutableBuild, Package, State, check_agent_id

from .exchange_reader import ExchangeReader, ExchangeRegistry, ReaderSource, ReportStatus, as_resolver, normalize_url
from .store import InputClosed, Run, RunKey, RunStore

log = logging.getLogger("pxc.executor")
T = TypeVar("T")

INSTRUCTIONS = """Runs the package an accepted agreement names, as often as its terms allow.
0. Right after acceptance, either party may call prepare(exchange_url, neg_id): the executor builds the
   agreed package into a native executable and audits its compiled code, so the first run starts fast.
1. The client calls open_run(exchange_url, neg_id) for each run. The executor fetches the agreement
   with its own exchange token, checks the package digest and asks the exchange to open run N
   (refused if the agreement is closed, expired or out of runs). The reply has the run number and
   the input/output slots with the role ("client"/"provider"/"both") that owns each.
2. Each party calls submit_input(neg_id, slot, payload, run) for its own slots. Inputs stay private.
   The provider learns of the run from the exchange's run_opened event. A slot may be replaced until
   the last input arrives; then the run starts.
3. Poll run_status(neg_id, run); once it is "completed", get_output(neg_id, run) returns your outputs.
`run` defaults to the latest run of the negotiation."""


class ExecutorServer:
    """The executor's MCP server plus its state. Mount `.mcp` behind `.wrap` (bearer auth)."""

    def __init__(self, db: Database | str | Path, readers: ReaderSource | ExchangeRegistry,
                 lean: LeanToolkit, clock: Clock | None, executor_id: str, *,
                 run_timeout_s: int = 3600, build_timeout_s: int = 3600, max_input_bytes: int = 1 << 20):
        self.executor_id = check_agent_id(executor_id)
        self.db = db if isinstance(db, Database) else Database(db)
        self.tokens = TokenStore(self.db)
        self.store = RunStore(self.db)
        self.lean, self.clock = lean, clock or SystemClock()
        self.run_timeout_s, self.max_input_bytes = run_timeout_s, max_input_bytes
        self.build_timeout_s = build_timeout_s
        self._executables: dict[str, ExecutableBuild] = {}
        self._builds: dict[str, asyncio.Lock] = {}
        self._resolve_reader = as_resolver(readers)
        self._tasks: set[asyncio.Task[Any]] = set()
        self._active: set[RunKey] = set()
        self.mcp = self._build_mcp()

    def wrap(self, app: Any) -> Any:
        return BearerAuthMiddleware(app, self.tokens)

    def mounted(self, prefix: str = "/executor") -> Mounted:
        """For `core.hosting.build_app`; also pass `background=[executor.resume]`."""
        return Mounted(prefix, self.mcp, wrap=self.wrap)

    async def resume(self) -> None:
        """After a restart: rerun interrupted runs and resend final reports the exchange missed."""
        for run in self.store.by_status("opened"):
            if self.store.start(run.key, self.clock.now()):
                self._spawn(self._execute(run.key))
        for run in self.store.by_status("running"):
            self._spawn(self._execute(run.key))
        for run in self.store.by_status("completed", "failed"):
            if run.reported_status != run.status and not self._report_refused(run, run.status):
                self._spawn(self._report_final(run.key))

    async def drain(self) -> None:
        """Wait until every background run and report has finished (tests, shutdown)."""
        while self._tasks:
            await asyncio.gather(*list(self._tasks), return_exceptions=True)

    def _spawn(self, coro: Awaitable[Any]) -> None:
        task = asyncio.ensure_future(coro)
        self._tasks.add(task)
        task.add_done_callback(self._task_done)

    def _task_done(self, task: asyncio.Task[Any]) -> None:
        self._tasks.discard(task)
        if not task.cancelled() and (error := task.exception()) is not None:
            log.error("executor background task failed", exc_info=error)

    async def _agreed_package(self, caller: str, exchange_url: str, neg_id: str, *,
                              client_only: bool) -> tuple[str, ExchangeReader, Agreement, Package, str]:
        """The accepted agreement naming this executor and its package, after every check of the trust
        model: (exchange url, reader, agreement, package, package digest)."""
        url = normalize_url(exchange_url)
        if not NEG_ID.match(neg_id):
            raise ToolError(f"invalid neg_id {neg_id!r}")
        reader = self._resolve_reader(url)
        if reader is None:
            raise ToolError(f"unknown exchange {url!r}; this executor holds tokens only for registered exchanges")
        neg = await _ask(reader.get_negotiation, "get_negotiation", neg_id)
        if caller not in (neg.client, neg.provider):
            raise ToolError("refused: the caller is not a party to this agreement")
        if client_only and caller != neg.client:
            raise ToolError("refused: only the agreement's client starts runs; the provider serves them")
        agreement = neg.agreement
        if agreement is None or neg.state != State.ACCEPTED:
            raise ToolError(f"refused: the negotiation is {neg.state.value}; runs open only while the "
                            "agreement is accepted")
        if (agreement.neg_id, agreement.client, agreement.provider) != (neg_id, neg.client, neg.provider):
            raise ToolError("refused: the agreement does not match the negotiation")
        if agreement.executor is None or agreement.executor.executor_id != self.executor_id:
            named = agreement.executor.executor_id if agreement.executor else None
            raise ToolError(f"refused: the agreement names executor {named!r}, not {self.executor_id!r}")

        fetched = await _ask(reader.fetch_package, "fetch_package", neg_id, agreement.round)
        package = fetched.package
        sha = digest(package)
        if fetched.round != agreement.round or sha != agreement.package_sha256 \
                or fetched.package_sha256 != agreement.package_sha256:
            raise ToolError(f"refused: package digest mismatch (agreed {agreement.package_sha256}, "
                            f"round {agreement.round}; served {sha}, round {fetched.round})")
        problem = runnable_problem(package, agreement.provider)
        if problem:
            raise ToolError(f"refused: {problem}")
        return url, reader, agreement, package, sha

    async def prepare(self, caller: str, exchange_url: str, neg_id: str) -> dict[str, Any]:
        _, _, _, package, sha = await self._agreed_package(caller, exchange_url, neg_id, client_only=False)
        build = await self._executable(package, sha)
        return {"neg_id": neg_id, "package_sha256": sha, "ok": build.ok,
                "executable": _executable_view(build),
                "error": None if build.ok else "the package did not pass the native build and compiled-code audit"}

    async def _executable(self, package: Package, sha: str) -> ExecutableBuild:
        """Reuse a locally audited executable after validating persistent cache inputs.

        Toolkits without persistent evidence retain their process-local build. A
        failed build is not kept, so a later run retries it.
        """
        lock = self._builds.setdefault(sha, asyncio.Lock())
        async with lock:
            if sha not in self._executables or getattr(self.lean, "persistent_native_cache", False):
                build = await asyncio.to_thread(self.lean.build_executable, package, sha, self.build_timeout_s)
                if not build.ok:
                    log.warning("native build of package %s failed: %s", sha[:12], build.diagnostics[-2000:])
                    return build
                self._executables[sha] = build
            return self._executables[sha]

    async def open_run(self, caller: str, exchange_url: str, neg_id: str) -> dict[str, Any]:
        url, reader, agreement, package, sha = await self._agreed_package(caller, exchange_url, neg_id,
                                                                          client_only=True)
        record = await _ask(reader.open_run, "open_run", neg_id, caller)
        key = RunKey(url, neg_id, record.run)
        try:
            run = self.store.create(key, agreement=agreement, package=package, package_sha256=sha,
                                    opened_by=caller, at=self.clock.now())
        except sqlite3.IntegrityError:
            raise ToolError(f"run {record.run} of {neg_id} already exists on this executor") from None
        try:
            await asyncio.to_thread(self.lean.materialize, agreement.provider, "Candidates", package.files)
        except LeanError as error:
            self._finish_failed(run, f"cannot materialize the agreed package: {error}")
            await self._report_final(key)
            raise ToolError(f"refused: cannot materialize the package: {error}") from None
        now = self.clock.now()
        self.store.set_materialized(key, now)
        if sha not in self._executables:
            self._spawn(self._executable(package, sha))
        if not run.inputs_spec and self.store.start(key, now):
            self._spawn(self._execute(key))
        return self._view(self._get(run))

    async def submit_input(self, caller: str, neg_id: str, slot: str, payload: Any,
                           exchange_url: str = "", run: int | None = None) -> dict[str, Any]:
        found = self._resolve(caller, neg_id, exchange_url, run)
        spec = found.inputs_spec
        if slot not in spec:
            raise ToolError(f"unknown input slot {slot!r}; the package's inputs are {sorted(spec)}")
        if spec[slot] not in found.roles(caller):
            raise ToolError(f"refused: input slot {slot!r} belongs to the {spec[slot]}")
        if len(canonical(payload)) > self.max_input_bytes:
            raise ToolError(f"refused: payload exceeds {self.max_input_bytes} bytes")
        try:
            replaced, started = self.store.submit_input(found.key, slot, payload, by=caller, at=self.clock.now())
        except InputClosed as closed:
            raise ToolError(f"refused: inputs of run {found.run} are closed, the run is {closed.status}") from None
        if started:
            self._spawn(self._execute(found.key))
        received = self.store.received(found.key)
        return {"neg_id": found.neg_id, "run": found.run, "slot": slot, "replaced": replaced,
                "received": received, "missing": sorted(set(spec) - set(received)),
                "status": self._get(found).status}

    def run_status(self, caller: str, neg_id: str, exchange_url: str = "", run: int | None = None) -> dict[str, Any]:
        found = self._resolve(caller, neg_id, exchange_url, run)
        return {"neg_id": found.neg_id, "run": found.run, "exchange_url": found.exchange_url,
                "status": found.status, "received": self.store.received(found.key),
                "started_at": _iso(found.started_at), "finished_at": _iso(found.finished_at),
                "error": found.error, "reported": found.reported_status,
                "executable_sha256": found.executable_sha256,
                "capabilities": capabilities.run_capabilities(found.package, found.package_sha256, found.agreement,
                                                              found.run)}

    def list_runs(self, caller: str, neg_id: str, exchange_url: str = "") -> dict[str, Any]:
        latest = self._resolve(caller, neg_id, exchange_url, None)
        runs = self.store.all_runs(latest.exchange_url, latest.neg_id)
        return {"neg_id": neg_id, "runs": [{"run": r.run, "status": r.status, "opened_at": _iso(r.opened_at),
                                            "finished_at": _iso(r.finished_at), "error": r.error} for r in runs]}

    def get_output(self, caller: str, neg_id: str, exchange_url: str = "", run: int | None = None) -> dict[str, Any]:
        found = self._resolve(caller, neg_id, exchange_url, run)
        if found.status != "completed" or found.outputs is None:
            detail = f": {found.error}" if found.error else ""
            raise ToolError(f"no outputs: run {found.run} is {found.status}{detail}")
        caps = capabilities.run_capabilities(found.package, found.package_sha256, found.agreement, found.run)
        return {slot: found.outputs[slot] for slot in found.outputs_spec
                if slot in found.outputs and capabilities.allows(caps["outputs"][slot]["readers"], caller)}

    async def _execute(self, key: RunKey) -> None:
        if key in self._active:
            return
        self._active.add(key)
        try:
            await self._execute_once(key)
        finally:
            self._active.discard(key)

    async def _execute_once(self, key: RunKey) -> None:
        try:
            run = self.store.get(key)
            if run is None or run.status != "running":
                return
            reader = self._resolve_reader(key.exchange_url)
            if reader is None:
                return self._finish_failed(run, "the exchange is no longer configured on this executor")
            if run.reported_status is None:
                ok, error = await self._report(run, reader, "executing", f"executing run {run.run}")
                if not ok:
                    self._finish_failed(run, f"the exchange did not acknowledge execution: {error}")
                    return await self._report_final(key)
            try:
                await asyncio.to_thread(self.lean.materialize, run.provider, "Candidates", run.package.files)
            except LeanError as error:
                self._finish_failed(run, f"cannot materialize the agreed package: {error}")
                return await self._report_final(key)

            build = await self._executable(run.package, run.package_sha256)
            if not build.ok or build.sha256 is None:
                self._finish_failed(run, "the agreed package did not pass the native build and compiled-code audit",
                                    stderr=build.diagnostics)
                return await self._report_final(key)
            self.store.set_executable(key, build.sha256)
            stdin = json.dumps(prepared_inputs(run, self.store.inputs(key)), sort_keys=True, ensure_ascii=False)
            try:
                result = await asyncio.to_thread(self.lean.run_executable, build, stdin, self.run_timeout_s)
            except Exception as error:  # noqa: BLE001 - any toolkit failure fails the run
                self._finish_failed(run, f"the executable could not run ({type(error).__name__})",
                                    stderr=f"{type(error).__name__}: {error}")
                return await self._report_final(key)

            if not result.ok:
                self._finish_failed(run, f"the executable exited with code {result.exit_code}",
                                    stdout=result.stdout, stderr=result.stderr)
            else:
                outputs, problem = parse_outputs(result.stdout, run.outputs_spec)
                if outputs is None:
                    self._finish_failed(run, problem or "bad output", stdout=result.stdout, stderr=result.stderr)
                else:
                    self.store.finish(key, status="completed", at=self.clock.now(), outputs=outputs,
                                      output_sha256=digest(outputs), stdout=result.stdout, stderr=result.stderr)
            await self._report_final(key)
        except Exception:
            log.exception("executor run %s crashed", key)
            run = self.store.get(key)
            if run is not None and run.status == "running":
                self._finish_failed(run, "internal executor error")
                await self._report_final(key)

    def _finish_failed(self, run: Run, error: str, *, stdout: str | None = None, stderr: str | None = None) -> None:
        self.store.finish(run.key, status="failed", at=self.clock.now(), error=error, stdout=stdout, stderr=stderr)

    async def _report_final(self, key: RunKey) -> None:
        run = self.store.get(key)
        if run is None or run.status not in ("completed", "failed") or run.reported_status == run.status:
            return
        reader = self._resolve_reader(key.exchange_url)
        if reader is None:
            self.store.record_report(key, run.status, ok=False, error="unreachable: exchange not configured",
                                     at=self.clock.now())
            return
        if run.status == "completed":
            slots = ", ".join(sorted(run.outputs or {})) or "none"
            await self._report(run, reader, "completed", f"run {run.run} completed by executable sha256 "
                               f"{run.executable_sha256}; output slots: {slots}", run.output_sha256)
        else:
            await self._report(run, reader, "failed", f"run {run.run} failed: {run.error}")

    async def _report(self, run: Run, reader: ExchangeReader, status: ReportStatus, summary: str,
                      output_sha256: str | None = None) -> tuple[bool, str | None]:
        try:
            await reader.report_run(run.neg_id, run.run, status, summary, output_sha256)
        except ToolCallError as error:
            message = f"refused: {error.message}"
        except Exception as error:  # noqa: BLE001 - network or protocol failure
            message = f"unreachable: {type(error).__name__}: {error}"
        else:
            self.store.record_report(run.key, status, ok=True, error=None, at=self.clock.now())
            return True, None
        log.warning("report_run(%s #%s, %s) to %s failed: %s", run.neg_id, run.run, status, run.exchange_url, message)
        self.store.record_report(run.key, status, ok=False, error=message, at=self.clock.now())
        return False, message

    def _report_refused(self, run: Run, status: str) -> bool:
        attempts = [r for r in self.store.reports(run.key) if r["status"] == status]
        return bool(attempts) and (attempts[-1]["error"] or "").startswith("refused:")

    def _get(self, run: Run) -> Run:
        fresh = self.store.get(run.key)
        assert fresh is not None
        return fresh

    def _resolve(self, caller: str, neg_id: str, exchange_url: str, run: int | None) -> Run:
        if exchange_url:
            url = normalize_url(exchange_url)
            if run is None:
                candidates = [r for r in self.store.find(neg_id) if r.exchange_url == url]
            else:
                one = self.store.get(RunKey(url, neg_id, run))
                candidates = [one] if one else []
        else:
            candidates = self.store.find(neg_id, run)
        mine = [r for r in candidates if r.roles(caller)]
        if not mine:
            which = f"run {run} of {neg_id}" if run is not None else f"run of {neg_id}"
            raise ToolError(f"no {which} that you are a party to; the client starts runs with open_run")
        if len(mine) > 1:
            raise ToolError(f"{neg_id} has runs on several exchanges; pass exchange_url")
        return mine[0]

    def _view(self, run: Run) -> dict[str, Any]:
        return {"neg_id": run.neg_id, "run": run.run, "exchange_url": run.exchange_url, "round": run.round,
                "package_sha256": run.package_sha256, "inputs": run.inputs_spec,
                "outputs": run.outputs_spec, "status": run.status,
                "received": self.store.received(run.key), "executable_sha256": run.executable_sha256,
                "capabilities": capabilities.run_capabilities(run.package, run.package_sha256, run.agreement,
                                                              run.run)}

    def _build_mcp(self) -> MCPServer:
        mcp = MCPServer("pxc-executor", instructions=INSTRUCTIONS)

        @mcp.tool()
        async def whoami() -> dict[str, Any]:
            """Authenticate without starting a run; return your agent id and this executor's id."""
            return {"agent_id": require_agent(), "executor_id": self.executor_id}

        @mcp.tool()
        async def prepare(exchange_url: str, neg_id: str) -> dict[str, Any]:
            """Either party, right after acceptance: build the agreed package into a native executable
            and audit its compiled code (no extern, implemented_by or unsafe code outside the Lean core;
            standard axioms only). Later runs reuse the binary. Returns {ok, package_sha256,
            executable: {sha256, architecture, audit}}; a package that fails here never runs."""
            return await self.prepare(require_agent(), exchange_url, neg_id)

        @mcp.tool()
        async def open_run(exchange_url: str, neg_id: str) -> dict[str, Any]:
            """Client: start a new run of an accepted agreement. The executor fetches the agreement and
            package, recomputes the package digest, asks the exchange to open run N (refused if the
            agreement is closed, expired or out of runs) and materializes the files.
            Returns {neg_id, run, inputs, outputs, status, ...}; inputs/outputs map slot -> owning role."""
            return await self.open_run(require_agent(), exchange_url, neg_id)

        @mcp.tool()
        async def submit_input(neg_id: str, slot: str, payload: Any, run: int | None = None,
                               exchange_url: str = "") -> dict[str, Any]:
            """Send your private input for one of your slots of a run (default: the latest run; any JSON
            value; a string holding a JSON array or object is decoded first). Replacing is allowed until
            the last input arrives, which starts the run. `exchange_url` is only needed if the same
            neg_id exists on two exchanges."""
            return await self.submit_input(require_agent(), neg_id, slot, payload, exchange_url, run)

        @mcp.tool()
        async def run_status(neg_id: str, run: int | None = None, exchange_url: str = "") -> dict[str, Any]:
            """{run, status: opened|running|completed|failed, received: [slot], started_at, finished_at, error,
            capabilities}: `capabilities` gives each input and output slot its CaMeL capability (readers,
            sources, and for outputs released to the client the declassification that justified it)."""
            return self.run_status(require_agent(), neg_id, exchange_url, run)

        @mcp.tool()
        async def list_runs(neg_id: str, exchange_url: str = "") -> dict[str, Any]:
            """Every run of this agreement on this executor: {runs: [{run, status, opened_at, ...}]}."""
            return self.list_runs(require_agent(), neg_id, exchange_url)

        @mcp.tool()
        async def get_output(neg_id: str, run: int | None = None, exchange_url: str = "") -> dict[str, Any]:
            """{slot: value} for the output slots of your role plus those marked "both", for a completed
            run (default: the latest run)."""
            return self.get_output(require_agent(), neg_id, exchange_url, run)

        return mcp


def build_server(db: Database | str | Path, readers: ReaderSource | ExchangeRegistry, lean: LeanToolkit,
                 clock: Clock | None, executor_id: str, **options: Any) -> ExecutorServer:
    """Factory used by the host and the CLI. `readers` maps exchange URL -> ExchangeReader (or is a
    callable/`ExchangeRegistry` resolving a URL). Options: `run_timeout_s`, `max_input_bytes`."""
    return ExecutorServer(db, readers, lean, clock, executor_id, **options)


def runnable_problem(package: Package, provider: str) -> str | None:
    """Why the executor will not run this package, or None."""
    if package.io is None:
        return "the package declares no io contract"
    if not package.entrypoint:
        return "the package has no entrypoint"
    root = relative_dir(provider, "Candidates")
    for rel in package.files:
        path = PurePosixPath(rel)
        if path.is_absolute() or ".." in path.parts or not rel.startswith(root + "/") or path.suffix != ".lean":
            return f"package file {rel!r} is outside {root}/"
    if package.entrypoint not in package.files:
        return f"the entrypoint {package.entrypoint!r} is not one of the package files"
    return None


def prepared_inputs(run: Run, inputs: dict[str, Any]) -> dict[str, Any]:
    """The entrypoint's stdin. With a declared data interface, each provider input that is a list of
    rows is normalized to it first (Lean `Schema.normalize`): the code sees only declared fields with
    values of the declared format."""
    io = run.package.io
    if io is None or io.interface is None:
        return inputs
    out = dict(inputs)
    for slot, owner in io.inputs.items():
        if owner == "provider" and isinstance(out.get(slot), list):
            out[slot] = capabilities.normalize(io.interface.data_schema, out[slot])
    return out


def parse_outputs(stdout: str, outputs_spec: dict[str, str]) -> tuple[dict[str, Any] | None, str | None]:
    """The entrypoint prints one JSON object {slot: value}. Accept the whole stdout or, failing that,
    its last non-empty line (Lean may print warnings first). Keep only declared slots; all of them
    must be present. Errors never quote the output (it may contain other parties' results)."""
    text = stdout.strip()
    lines = [line for line in text.splitlines() if line.strip()]
    value: Any = None
    for candidate in [text] + lines[-1:]:
        try:
            value = json.loads(candidate)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict):
            break
    if not isinstance(value, dict):
        return None, "the entrypoint did not print a JSON object"
    missing = sorted(set(outputs_spec) - set(value))
    if missing:
        return None, f"the entrypoint output lacks declared slots {missing}"
    return {slot: value[slot] for slot in outputs_spec}, None


async def _ask(method: Callable[..., Awaitable[T]], tool: str, *args: Any) -> T:
    try:
        return await method(*args)
    except ToolCallError as error:
        raise ToolError(f"exchange refused {tool}: {error.message}") from None
    except ValidationError as error:
        raise ToolError(f"exchange returned a malformed {tool} reply: {error.error_count()} errors") from None
    except ToolError:
        raise
    except Exception as error:  # noqa: BLE001 - network failure
        raise ToolError(f"exchange unreachable for {tool}: {type(error).__name__}") from None


def _executable_view(build: ExecutableBuild) -> dict[str, Any] | None:
    if not build.ok:
        return None
    audit = {k: build.audit.get(k) for k in ("status", "axioms", "reachable", "core_externs", "core_modules")}
    return {"sha256": build.sha256, "architecture": build.architecture, "audit": audit,
            "reused": build.reused, "inputs_sha256": build.inputs_sha256, "duration_s": build.duration_s}


def _iso(value: Any) -> str | None:
    return value.isoformat() if value else None
