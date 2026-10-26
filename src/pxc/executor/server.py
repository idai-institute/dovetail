"""The executor: runs the agreed package once both parties have sent their private inputs.

Trust model (v1): we trust that the code that runs is the code agreed; there is no attestation.
The executor does check, before anything runs, that

- the caller is the agreement's client or provider (executor-issued bearer token -> agent id);
- the agreement names this executor (`agreement.executor.executor_id == executor_id`);
- `digest(package)`, recomputed here from the package the exchange serves for the agreed round,
  equals `agreement.package_sha256`;
- every package file lies under `Dovetail/Exchange/Candidates/<provider>/` and the entrypoint is
  one of those files. The files are materialized at `open_run` and again right before the run, so
  edits made to the shared tree in between are overwritten by the agreed bytes.

Inputs never leave the executor. `run_status` and failure reports carry no payload, stdout or
stderr; `get_output` returns only the output slots for the caller's role plus those marked "both".

Execution starts as soon as the last input arrives: the executor reports `executing` to the
exchange (the exchange's acceptance of that report is the go-ahead, so a withdrawn or expired
negotiation never runs), runs the entrypoint off the event loop, then reports `completed` with
`output_sha256 = digest(outputs)` or `failed`.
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

from pxc.core.auth import BearerAuthMiddleware, TokenStore, require_agent
from pxc.core.clock import Clock, SystemClock
from pxc.core.db import Database
from pxc.core.digest import canonical, digest
from pxc.core.hosting import Mounted
from pxc.core.lean_api import LeanError, LeanToolkit, relative_dir
from pxc.core.mcp_client import ToolCallError
from pxc.core.models import NEG_ID, Package, State, check_agent_id

from .exchange_reader import ExchangeReader, ExchangeRegistry, ReaderSource, ReportStatus, as_resolver, normalize_url
from .store import InputClosed, Run, RunStore

log = logging.getLogger("pxc.executor")
T = TypeVar("T")

INSTRUCTIONS = """Runs the package both parties agreed on an exchange.
1. Either party calls open_run(exchange_url, neg_id); the executor fetches the agreement with its own
   exchange token and checks the package digest. The reply lists the input and output slots and the
   role ("client"/"provider"/"both") that owns each.
2. Each party calls submit_input(neg_id, slot, payload) for its own slots. Inputs stay private.
   A slot may be resubmitted (replaced) until the last input arrives; then the run starts.
3. Poll run_status(neg_id); once it is "completed", get_output(neg_id) returns your outputs."""


class ExecutorServer:
    """The executor's MCP server plus its state. Mount `.mcp` behind `.wrap` (bearer auth)."""

    def __init__(self, db: Database | str | Path, readers: ReaderSource | ExchangeRegistry,
                 lean: LeanToolkit, clock: Clock | None, executor_id: str, *,
                 run_timeout_s: int = 3600, max_input_bytes: int = 1 << 20):
        self.executor_id = check_agent_id(executor_id)
        self.db = db if isinstance(db, Database) else Database(db)
        self.tokens = TokenStore(self.db)
        self.store = RunStore(self.db)
        self.lean, self.clock = lean, clock or SystemClock()
        self.run_timeout_s, self.max_input_bytes = run_timeout_s, max_input_bytes
        self._resolve_reader = as_resolver(readers)
        self._tasks: set[asyncio.Task[Any]] = set()
        self._active: set[tuple[str, str]] = set()  # runs executing in this process
        self.mcp = self._build_mcp()

    # --- hosting --------------------------------------------------------------------------------

    def wrap(self, app: Any) -> Any:
        return BearerAuthMiddleware(app, self.tokens)

    def mounted(self, prefix: str = "/executor") -> Mounted:
        """For `core.hosting.build_app`; also pass `background=[executor.resume]`."""
        return Mounted(prefix, self.mcp, wrap=self.wrap)

    async def resume(self) -> None:
        """After a restart: rerun interrupted runs and resend final reports the exchange missed."""
        for run in self.store.by_status("opened"):  # inputs complete but the start was lost
            if self.store.start(run.exchange_url, run.neg_id, self.clock.now()):
                self._spawn(self._execute(run.exchange_url, run.neg_id))
        for run in self.store.by_status("running"):
            self._spawn(self._execute(run.exchange_url, run.neg_id))
        for run in self.store.by_status("completed", "failed"):
            if run.reported_status != run.status and not self._report_refused(run, run.status):
                self._spawn(self._report_final(run.exchange_url, run.neg_id))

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

    # --- tools (caller already authenticated) ---------------------------------------------------

    async def open_run(self, caller: str, exchange_url: str, neg_id: str) -> dict[str, Any]:
        url = normalize_url(exchange_url)
        if not NEG_ID.match(neg_id):
            raise ToolError(f"invalid neg_id {neg_id!r}")
        existing = self.store.get(url, neg_id)
        if existing is not None:
            if not existing.roles(caller):
                raise ToolError("refused: the caller is not a party to this agreement")
            return self._view(existing)

        reader = self._resolve_reader(url)
        if reader is None:
            raise ToolError(f"unknown exchange {url!r}; this executor holds tokens only for registered exchanges")
        neg = await _ask(reader.get_negotiation, "get_negotiation", neg_id)
        if caller not in (neg.client, neg.provider):
            raise ToolError("refused: the caller is not a party to this agreement")
        agreement = neg.agreement
        if agreement is None or neg.state != State.ACCEPTED:
            raise ToolError(f"refused: the negotiation is {neg.state.value}; a run opens only after acceptance "
                            "and before execution")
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
        try:
            await asyncio.to_thread(self.lean.materialize, agreement.provider, "Candidates", package.files)
        except LeanError as error:
            raise ToolError(f"refused: cannot materialize the package: {error}") from None

        now = self.clock.now()
        try:
            run = self.store.create(exchange_url=url, agreement=agreement, package=package,
                                    package_sha256=sha, opened_by=caller, at=now)
        except sqlite3.IntegrityError:  # the other party opened it concurrently
            run = self.store.get(url, neg_id)
            assert run is not None
            return self._view(run)
        self.store.set_materialized(url, neg_id, now)
        if not run.inputs_spec and self.store.start(url, neg_id, now):
            self._spawn(self._execute(url, neg_id))
        return self._view(self._get(run))

    async def submit_input(self, caller: str, neg_id: str, slot: str, payload: Any,
                           exchange_url: str = "") -> dict[str, Any]:
        run = self._resolve(caller, neg_id, exchange_url)
        spec = run.inputs_spec
        if slot not in spec:
            raise ToolError(f"unknown input slot {slot!r}; the package's inputs are {sorted(spec)}")
        if spec[slot] not in run.roles(caller):
            raise ToolError(f"refused: input slot {slot!r} belongs to the {spec[slot]}")
        if len(canonical(payload)) > self.max_input_bytes:
            raise ToolError(f"refused: payload exceeds {self.max_input_bytes} bytes")
        try:
            replaced, started = self.store.submit_input(run.exchange_url, run.neg_id, slot, payload,
                                                        by=caller, at=self.clock.now())
        except InputClosed as closed:
            raise ToolError(f"refused: inputs are closed, the run is {closed.status}") from None
        if started:
            self._spawn(self._execute(run.exchange_url, run.neg_id))
        received = self.store.received(run.exchange_url, run.neg_id)
        return {"neg_id": run.neg_id, "slot": slot, "replaced": replaced, "received": received,
                "missing": sorted(set(spec) - set(received)),
                "status": self._get(run).status}

    def run_status(self, caller: str, neg_id: str, exchange_url: str = "") -> dict[str, Any]:
        run = self._resolve(caller, neg_id, exchange_url)
        return {"neg_id": run.neg_id, "exchange_url": run.exchange_url, "status": run.status,
                "received": self.store.received(run.exchange_url, run.neg_id),
                "started_at": _iso(run.started_at), "finished_at": _iso(run.finished_at),
                "error": run.error, "reported": run.reported_status}

    def get_output(self, caller: str, neg_id: str, exchange_url: str = "") -> dict[str, Any]:
        run = self._resolve(caller, neg_id, exchange_url)
        if run.status != "completed" or run.outputs is None:
            detail = f": {run.error}" if run.error else ""
            raise ToolError(f"no outputs: the run is {run.status}{detail}")
        roles = run.roles(caller) | {"both"}
        return {slot: run.outputs[slot] for slot, role in run.outputs_spec.items()
                if role in roles and slot in run.outputs}

    # --- execution ------------------------------------------------------------------------------

    async def _execute(self, url: str, neg_id: str) -> None:
        if (url, neg_id) in self._active:
            return
        self._active.add((url, neg_id))
        try:
            await self._execute_once(url, neg_id)
        finally:
            self._active.discard((url, neg_id))

    async def _execute_once(self, url: str, neg_id: str) -> None:
        try:
            run = self.store.get(url, neg_id)
            if run is None or run.status != "running":
                return
            reader = self._resolve_reader(url)
            if reader is None:
                return self._finish_failed(run, "the exchange is no longer configured on this executor")
            if run.reported_status is None:
                ok, error = await self._report(run, reader, "executing", f"executing round {run.round}")
                if not ok:
                    self._finish_failed(run, f"the exchange did not acknowledge execution: {error}")
                    return await self._report_final(url, neg_id)
            try:
                await asyncio.to_thread(self.lean.materialize, run.provider, "Candidates", run.package.files)
            except LeanError as error:
                self._finish_failed(run, f"cannot materialize the agreed package: {error}")
                return await self._report_final(url, neg_id)

            stdin = json.dumps(self.store.inputs(url, neg_id), sort_keys=True, ensure_ascii=False)
            assert run.package.entrypoint is not None
            try:
                result = await asyncio.to_thread(self.lean.run_entrypoint, run.package.entrypoint, stdin,
                                                 self.run_timeout_s)
            except Exception as error:  # noqa: BLE001 - any toolkit failure fails the run
                self._finish_failed(run, f"the entrypoint could not run ({type(error).__name__})",
                                    stderr=f"{type(error).__name__}: {error}")
                return await self._report_final(url, neg_id)

            if not result.ok:
                self._finish_failed(run, f"the entrypoint exited with code {result.exit_code}",
                                    stdout=result.stdout, stderr=result.stderr)
            else:
                outputs, problem = parse_outputs(result.stdout, run.outputs_spec)
                if outputs is None:
                    self._finish_failed(run, problem or "bad output", stdout=result.stdout, stderr=result.stderr)
                else:
                    self.store.finish(url, neg_id, status="completed", at=self.clock.now(), outputs=outputs,
                                      output_sha256=digest(outputs), stdout=result.stdout, stderr=result.stderr)
            await self._report_final(url, neg_id)
        except Exception:
            log.exception("executor run %s %s crashed", url, neg_id)
            run = self.store.get(url, neg_id)
            if run is not None and run.status == "running":
                self._finish_failed(run, "internal executor error")
                await self._report_final(url, neg_id)

    def _finish_failed(self, run: Run, error: str, *, stdout: str | None = None, stderr: str | None = None) -> None:
        self.store.finish(run.exchange_url, run.neg_id, status="failed", at=self.clock.now(),
                          error=error, stdout=stdout, stderr=stderr)

    async def _report_final(self, url: str, neg_id: str) -> None:
        run = self.store.get(url, neg_id)
        if run is None or run.status not in ("completed", "failed") or run.reported_status == run.status:
            return
        reader = self._resolve_reader(url)
        if reader is None:
            self.store.record_report(url, neg_id, run.status, ok=False,
                                     error="unreachable: exchange not configured", at=self.clock.now())
            return
        if run.status == "completed":
            slots = ", ".join(sorted(run.outputs or {})) or "none"
            await self._report(run, reader, "completed", f"completed; output slots: {slots}", run.output_sha256)
        else:
            await self._report(run, reader, "failed", f"failed: {run.error}")

    async def _report(self, run: Run, reader: ExchangeReader, status: ReportStatus, summary: str,
                      output_sha256: str | None = None) -> tuple[bool, str | None]:
        try:
            await reader.report_execution(run.neg_id, status, summary, output_sha256)
        except ToolCallError as error:
            message = f"refused: {error.message}"
        except Exception as error:  # noqa: BLE001 - network or protocol failure
            message = f"unreachable: {type(error).__name__}: {error}"
        else:
            self.store.record_report(run.exchange_url, run.neg_id, status, ok=True, error=None, at=self.clock.now())
            return True, None
        log.warning("report_execution(%s, %s) to %s failed: %s", run.neg_id, status, run.exchange_url, message)
        self.store.record_report(run.exchange_url, run.neg_id, status, ok=False, error=message, at=self.clock.now())
        return False, message

    def _report_refused(self, run: Run, status: str) -> bool:
        attempts = [r for r in self.store.reports(run.exchange_url, run.neg_id) if r["status"] == status]
        return bool(attempts) and (attempts[-1]["error"] or "").startswith("refused:")

    # --- helpers --------------------------------------------------------------------------------

    def _get(self, run: Run) -> Run:
        fresh = self.store.get(run.exchange_url, run.neg_id)
        assert fresh is not None
        return fresh

    def _resolve(self, caller: str, neg_id: str, exchange_url: str) -> Run:
        if exchange_url:
            run = self.store.get(normalize_url(exchange_url), neg_id)
            candidates = [run] if run else []
        else:
            candidates = self.store.find(neg_id)
        mine = [run for run in candidates if run.roles(caller)]
        if not mine:
            raise ToolError(f"no run for {neg_id} that you are a party to; call open_run first")
        if len(mine) > 1:
            raise ToolError(f"{neg_id} has runs on several exchanges; pass exchange_url")
        return mine[0]

    def _view(self, run: Run) -> dict[str, Any]:
        return {"neg_id": run.neg_id, "exchange_url": run.exchange_url, "round": run.round,
                "package_sha256": run.package_sha256, "inputs": run.inputs_spec,
                "outputs": run.outputs_spec, "status": run.status,
                "received": self.store.received(run.exchange_url, run.neg_id)}

    def _build_mcp(self) -> MCPServer:
        mcp = MCPServer("pxc-executor", instructions=INSTRUCTIONS)

        @mcp.tool()
        async def open_run(exchange_url: str, neg_id: str) -> dict[str, Any]:
            """Open (or look up) the run for an accepted negotiation. The executor fetches the agreement
            and package from the exchange, recomputes the package digest and materializes the files.
            Returns {neg_id, inputs, outputs, status, ...}; inputs/outputs map slot -> owning role."""
            return await self.open_run(require_agent(), exchange_url, neg_id)

        @mcp.tool()
        async def submit_input(neg_id: str, slot: str, payload: Any, exchange_url: str = "") -> dict[str, Any]:
            """Send your private input for one of your slots (any JSON value; a string holding a JSON
            array or object is decoded first). Replacing is allowed until the last input arrives, which
            starts the run. `exchange_url` is only needed if the same neg_id exists on two exchanges."""
            return await self.submit_input(require_agent(), neg_id, slot, payload, exchange_url)

        @mcp.tool()
        async def run_status(neg_id: str, exchange_url: str = "") -> dict[str, Any]:
            """{status: opened|running|completed|failed, received: [slot], started_at, finished_at, error}."""
            return self.run_status(require_agent(), neg_id, exchange_url)

        @mcp.tool()
        async def get_output(neg_id: str, exchange_url: str = "") -> dict[str, Any]:
            """{slot: value} for the output slots of your role plus those marked "both"; only once the run
            is completed."""
            return self.get_output(require_agent(), neg_id, exchange_url)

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


def _iso(value: Any) -> str | None:
    return value.isoformat() if value else None
