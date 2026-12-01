"""The real party-side Lean toolkit (implements `pxc.core.lean_api.LeanToolkit`).

Every Lean/Lake invocation runs through `scripts/resource_limited_run.py` inside the shared
workspace, holding the workspace fcntl lock (`.pxc-lean.lock`), so there is one Lean job at a
time and no source write while a build may read the sources. Logs and receipt JSON go below
`receipts_dir` (default `work/receipts/`).

Decisions (see docs/lean.md):
- `compile` runs `lake build <module>`, not `lake env lean <file>`: dependents (the candidate,
  `check-request`, `specification.py`, executor entrypoints) import the module's `.olean`, and a
  module may import the party's own helper modules, which `lake env lean` would not build.
  Output mentioning `declaration uses 'sorry'` (Lean 4.34: backquoted) counts as a failed compile.
- `check_request` writes the package files itself (they must lie under some
  `Dovetail/Exchange/Candidates/<agent>/`), requires the manifest module to be one of the
  package files, and binds the receipt to `digest(package)`, the seal file digest, and the
  report's own `specification_sha256`, all re-checked after Dovetail finishes.
- `run_entrypoint` first `lake build`s the local `Dovetail.*` modules the entrypoint imports,
  then runs `lake env lean --run`. Stdin (private inputs) is never written to logs.
- `build_executable` compiles an agreed package's entrypoint natively and audits the compiled code
  (`pxc.lean.native`); `run_executable` runs that binary through the limiter without the workspace
  lock, after checking its digest is still the audited one.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
import time
import uuid
from datetime import datetime
from pathlib import Path
from typing import Any

from pxc.core.clock import Clock, SystemClock
from pxc.core.config import dovetail_workspace
from pxc.core.digest import digest
from pxc.core.exec_format import (CHECKS_PACKAGE, DATA_ACCESS, FAMILIES, SPEC_FORMAT_HELP, adequacy_check_module,
                                  family_of_io,
                                  format_check_module, is_executable, spec_check_module, structural_problems)
from pxc.core.lean_api import Area, LeanError, module_path, relative_dir
from pxc.core.models import (AGENT_ID, CheckReceipt, CompileResult, ExecutableBuild, Package, ReleaseCeiling, RunResult,
                             SealResult)
from pxc.core.release_ceiling import (CHECK_NAME, axiom_problems, ceiling_check_text, ceiling_digest, parse_axioms,
                                      proof_name, side_module)

from . import native, native_cache
from .lock import workspace_lock
from .runner import LIMITER, Completed, limited, run
from .workspace import executables_root, receipts_root

NAME = re.compile(r"^[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*$")
MANIFEST_SCHEMAS = ("dovetail-verification-v1", "dovetail-verification-v2", "dovetail-verification-v3")
IMPORT = re.compile(r"^\s*import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", re.MULTILINE)
CANDIDATES = "Dovetail/Exchange/Candidates/"
BANNER = re.compile(r"^Build limits: .*LEAN_NUM_THREADS=1\n", re.MULTILINE)
SORRY = re.compile(r"declaration uses ['`]sorry['`]")
STATUS_LINE = re.compile(r"^(?:✔|⚠|✖|ℹ)\s*\[\d+/\d+\]\s+\S+\s+(\S+)")


def check_module_name(module: str) -> str:
    if not NAME.fullmatch(module) or not module.startswith("Dovetail."):
        raise LeanError(f"expected a module under the Dovetail library, got {module!r}")
    return module


def check_relative_lean(rel: str) -> Path:
    path = Path(rel)
    if path.is_absolute() or ".." in path.parts or not rel.endswith(".lean") or "\\" in rel:
        raise LeanError(f"{rel!r} is not a relative .lean path inside the Dovetail tree")
    return path


def candidate_paths_ok(files: dict[str, str], module: str) -> None:
    """Package files may only live in the candidate area of the provider owning the module."""
    module_file = module_path(module)
    if not module_file.startswith(CANDIDATES):
        raise LeanError(f"the manifest module must live under {CANDIDATES}<agent>/")
    agent = module_file[len(CANDIDATES):].split("/", 1)[0]
    if not AGENT_ID.fullmatch(agent):
        raise LeanError(f"{agent!r} is not an agent id")
    root = f"{CANDIDATES}{agent}/"
    for rel in files:
        check_relative_lean(rel)
        if not rel.startswith(root):
            raise LeanError(f"package file {rel!r} is outside {root}")


def filter_build_output(output: str, focus: str = "Dovetail/Exchange/") -> str:
    """Keep Lake's lines about our tree and every error; drop upstream replay warnings."""
    kept: list[str] = []
    keep_block = True
    for line in BANNER.sub("", output).splitlines():
        status = STATUS_LINE.match(line)
        if status:
            module = status.group(1)
            keep_block = module.startswith("Dovetail.Exchange") or line.startswith("✖")
        elif line.startswith("trace: .> LEAN_PATH="):
            continue
        if keep_block or line.startswith("error") or focus in line:
            kept.append(line)
    return "\n".join(kept).strip()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def last_json_line(text: str) -> dict[str, Any]:
    for line in reversed(text.strip().splitlines()):
        line = line.strip()
        if line.startswith("{"):
            return json.loads(line)
    raise LeanError("no JSON object in output")


class LeanToolkit:
    """Real Lean toolkit over a `pxc setup-dovetail` workspace."""

    persistent_native_cache = True

    def __init__(self, workspace: Path | None = None, receipts_dir: Path | None = None,
                 clock: Clock | None = None, *, seal_timeout_s: int = 3600,
                 build_timeout_s: int = 3600):
        self.workspace = Path(workspace or dovetail_workspace()).resolve()
        self.receipts_dir = Path(receipts_dir or receipts_root(self.workspace)).resolve()
        self.clock = clock or SystemClock()
        self.seal_timeout_s = seal_timeout_s
        self.build_timeout_s = build_timeout_s

    def _require_workspace(self, audit: bool = False) -> None:
        if not (self.workspace / "scripts" / "resource_limited_run.py").is_file():
            raise LeanError(f"{self.workspace} is not a Dovetail workspace; run `pxc setup-dovetail`")
        if audit and not (self.workspace / ".lake" / "build" / "bin" / "dovetail-audit").is_file():
            raise LeanError("dovetail-audit is not built; run `pxc setup-dovetail`")

    def _stamp(self) -> str:
        now: datetime = self.clock.now()
        return now.strftime("%Y%m%dT%H%M%S") + "-" + uuid.uuid4().hex[:6]

    def _log(self, kind: str, label: str) -> Path:
        safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", label)[-80:]
        return self.receipts_dir / "logs" / f"{self._stamp()}-{kind}-{safe}.log"

    def _run(self, command: list[str], timeout_s: float, log: Path, stdin: str | None = None,
             env: dict | None = None) -> Completed:
        return run(limited(command), cwd=self.workspace, timeout_s=timeout_s, stdin=stdin, env=env,
                   log_path=log)

    def _run_in(self, directory: Path, command: list[str], timeout_s: float, log: Path) -> Completed:
        """Like `_run`, from another directory (a native executable's Lake package)."""
        return run(limited(command, limiter=self.workspace / LIMITER), cwd=directory, timeout_s=timeout_s,
                   log_path=log)

    def _write(self, rel: str, text: str) -> Path:
        path = self.workspace / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.is_file() and path.read_text() == text:
            return path
        tmp = path.with_name(path.name + ".pxc-tmp")
        tmp.write_text(text)
        tmp.replace(path)
        return path

    def _build(self, modules: list[str], timeout_s: float, label: str) -> Completed:
        return self._run(["lake", "build", *modules], timeout_s, self._log("build", label))

    def materialize(self, agent_id: str, area: Area, files: dict[str, str]) -> list[Path]:
        if area not in ("Requests", "Candidates"):
            raise LeanError(f"unknown area {area!r}")
        root = relative_dir(agent_id, area) + "/"
        area_dir = (self.workspace / relative_dir(agent_id, area))
        for rel in files:  # keep: validate everything before writing anything
            if ".." in Path(rel).parts or Path(rel).is_absolute() or not rel.startswith(root) \
                    or not rel.endswith(".lean"):
                raise LeanError(f"{rel!r} is outside {root}")
            if area_dir.exists() and not (self.workspace / rel).resolve().is_relative_to(area_dir.resolve()):
                raise LeanError(f"{rel!r} escapes {root} through a link")
        with workspace_lock(self.workspace):
            return [self._write(rel, text) for rel, text in files.items()]

    def compile(self, module: str, timeout_s: int = 600) -> CompileResult:
        check_module_name(module)
        self._require_workspace()
        source = self.workspace / module_path(module)
        if not source.is_file():
            return CompileResult(ok=False, module=module,
                                 diagnostics=f"error: no source file {module_path(module)}")
        with workspace_lock(self.workspace):
            done = self._build([module], timeout_s, module)
        diagnostics = filter_build_output(done.output)
        if done.timed_out:
            diagnostics += f"\nerror: compile timed out after {timeout_s}s"
        ok = done.ok and not SORRY.search(done.output)
        if done.ok and not ok:
            diagnostics += "\nerror: the module (or a local import) uses sorry"
        return CompileResult(ok=ok, module=module, diagnostics=diagnostics.strip(),
                             log_path=done.log_path, duration_s=done.duration_s)

    def seal_spec(self, module: str, declaration: str, out_path: Path) -> SealResult:
        check_module_name(module)
        if not NAME.fullmatch(declaration):
            raise LeanError(f"invalid declaration name {declaration!r}")
        self._require_workspace(audit=True)
        out_path = Path(out_path).resolve()
        if out_path.exists():
            raise LeanError(f"refusing to overwrite {out_path}")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        log = self._log("seal", module)
        with workspace_lock(self.workspace):
            done = self._run([sys.executable, "scripts/specification.py", module, declaration,
                              str(out_path)], self.seal_timeout_s, log)
        if not done.ok:
            raise LeanError(f"sealing {declaration} failed (log {done.log_path}):\n"
                            + filter_build_output(done.output)[-4000:])
        printed = last_json_line(done.stdout)
        actual = sha256_file(out_path)
        if printed.get("sha256") != actual:
            raise LeanError(f"sealed file digest {actual} differs from reported {printed.get('sha256')}")
        sealed = json.loads(out_path.read_text())
        result = SealResult(module=module, declaration=declaration, path=str(out_path), sha256=actual,
                            local_modules=sorted(sealed.get("modules", {})))
        receipt = self.receipts_dir / "seals" / f"{self._stamp()}-{module}.json"
        receipt.parent.mkdir(parents=True, exist_ok=True)
        receipt.write_text(json.dumps({**result.model_dump(mode="json"), "log_path": done.log_path,
                                       "duration_s": done.duration_s}, indent=2) + "\n")
        return result

    def check_request(self, package: Package, package_sha256: str, seal: SealResult,
                      spec_source_sha256: str, timeout_s: int = 3600) -> CheckReceipt:
        started = self.clock.now()
        run_dir = self.receipts_dir / "checks" / f"{self._stamp()}-{package_sha256[:12]}"
        run_dir.mkdir(parents=True, exist_ok=True)
        report: dict[str, Any] = {}
        error: str | None = None
        log_path: str | None = None
        ok = False
        try:
            self._require_workspace(audit=True)
            self._precheck(package, package_sha256, seal)
            manifest = run_dir / "manifest.json"
            manifest.write_text(json.dumps(package.manifest, indent=2, sort_keys=True) + "\n")
            with workspace_lock(self.workspace):
                for rel, text in package.files.items():
                    self._write(rel, text)
                done = self._run([sys.executable, "scripts/dovetail.py", "check-request", str(manifest),
                                  "--specification", str(Path(seal.path).resolve()),
                                  "--specification-sha256", seal.sha256, "--json", "--model-only"],
                                 timeout_s, run_dir / "check-request.log")
                log_path = done.log_path
                self._postcheck(package, seal)
            if done.timed_out:
                raise LeanError(f"check-request timed out after {timeout_s}s")
            try:
                report = json.loads(done.stdout)
            except json.JSONDecodeError:
                raise LeanError("check-request produced no JSON report:\n" + done.output[-4000:]) from None
            ok, error = self._judge(report, package.manifest, seal)
            if ok and is_executable(package):
                ok, error = self._executor_format(package, seal)
                report["executor_format"] = "satisfied" if ok else "violated"
        except (LeanError, OSError, ValueError) as exc:
            ok, error = False, str(exc)
        receipt = CheckReceipt(kind="check-request", ok=ok, request_satisfied=ok,
                               package_sha256=package_sha256, spec_seal_sha256=seal.sha256,
                               spec_source_sha256=spec_source_sha256, report=report, error=error,
                               log_path=log_path, started_at=started, finished_at=self.clock.now())
        (run_dir / "receipt.json").write_text(receipt.model_dump_json(indent=2) + "\n")
        return receipt

    def build_executable(self, package: Package, package_sha256: str, timeout_s: int = 3600) -> ExecutableBuild:
        started = time.monotonic()
        entry = package.entrypoint or ""

        def failed(message: str, log_path: str | None = None) -> ExecutableBuild:
            return ExecutableBuild(ok=False, package_sha256=package_sha256, entrypoint=entry, diagnostics=message,
                                   log_path=log_path, duration_s=round(time.monotonic() - started, 3))

        try:
            self._require_workspace(audit=True)
            if digest(package) != package_sha256:
                raise LeanError("the package is not the one with the given digest")
            if entry not in package.files:
                raise LeanError("the package's entrypoint is not one of its files")
            candidate_paths_ok(package.files, str(package.manifest.get("module", "")))
        except LeanError as error:
            return failed(str(error))
        directory = executables_root(self.workspace) / package_sha256
        label = package_sha256[:12]
        with workspace_lock(self.workspace):
            for rel, text in package.files.items():
                self._write(rel, text)
            try:
                cache_key = native_cache.inputs(self.workspace, package)
            except OSError:
                cache_key = None
            if cache_key is not None:
                previous = native_cache.load(directory, package, cache_key)
                if previous is not None:
                    return previous.model_copy(update={"duration_s": round(time.monotonic() - started, 3)})
            native.prepare(directory, self.workspace, package.files[entry])
            # keep: Lake trusts existing outputs when inputs match; a cache miss must replace the executable.
            native.executable(directory).unlink(missing_ok=True)
            built = self._run_in(directory, ["lake", "build", native.TARGET], timeout_s,
                                 self._log("exec-build", label))
            if not built.ok:
                return failed("the native build failed:\n" + filter_build_output(built.output)[-4000:],
                              built.log_path)
            search = self._run_in(directory, ["lake", "env", "printenv", "LEAN_PATH"], timeout_s,
                                  self._log("exec-path", label))
            shadowed = native.shadowing_problem(search.stdout, directory) if search.ok else \
                "cannot read the executable's search path"
            if shadowed:
                return failed(shadowed, search.log_path)
            audit_bin = self.workspace / ".lake" / "build" / "bin" / "dovetail-audit"
            audited = self._run_in(directory, ["lake", "env", str(audit_bin), "--code", native.ROOT, "main"],
                                   timeout_s, self._log("exec-audit", label))
            try:
                report = last_json_line(audited.stdout) if audited.ok else {}
            except (LeanError, json.JSONDecodeError):
                report = {}
            problems = native.audit_problems(report) if audited.ok else [
                "the compiled-code audit failed:\n" + BANNER.sub("", audited.output).strip()[-4000:]]
            if problems:
                return failed("\n".join(problems), audited.log_path)
            if cache_key is not None:
                try:
                    if native_cache.inputs(self.workspace, package) != cache_key:
                        return failed("verification inputs changed during the native build", audited.log_path)
                except OSError:
                    return failed("verification inputs disappeared during the native build", audited.log_path)
            binary = native.executable(directory)
            build = ExecutableBuild(ok=True, package_sha256=package_sha256, entrypoint=entry, path=str(binary),
                                    sha256=sha256_file(binary), architecture=native.elf_architecture(binary),
                                    audit=report, log_path=audited.log_path, inputs_sha256=cache_key,
                                    duration_s=round(time.monotonic() - started, 3))
            if cache_key is not None:
                try:
                    native_cache.save(directory, package, cache_key, build)
                except (OSError, ValueError):
                    pass
            return build

    def run_executable(self, build: ExecutableBuild, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        def refused(reason: str) -> RunResult:
            return RunResult(ok=False, exit_code=None, stdout="", stderr=reason)

        if not (build.ok and build.path and build.sha256):
            return refused("no audited executable")
        binary = Path(build.path)
        if not binary.is_file() or sha256_file(binary) != build.sha256:
            return refused("the executable is missing or is not the audited binary")
        self._require_workspace()
        done = self._run([str(binary)], timeout_s, self._log("exec-run", build.package_sha256[:12]),
                         stdin=stdin, env=env)
        return RunResult(ok=done.ok, exit_code=done.returncode, stdout=done.stdout,
                         stderr=BANNER.sub("", done.stderr), duration_s=done.duration_s)

    def run_entrypoint(self, entrypoint: str, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        check_relative_lean(entrypoint)
        self._require_workspace()
        source = self.workspace / entrypoint
        if not source.is_file():
            return RunResult(ok=False, exit_code=None, stdout="", stderr=f"no entrypoint {entrypoint}")
        local = [m for m in IMPORT.findall(source.read_text()) if m.startswith("Dovetail.")]
        with workspace_lock(self.workspace):
            if local:
                built = self._build(local, timeout_s, "entrypoint-imports")
                if not built.ok:
                    return RunResult(ok=False, exit_code=built.returncode, stdout="",
                                     stderr="building entrypoint imports failed:\n"
                                     + filter_build_output(built.output)[-4000:],
                                     duration_s=built.duration_s)
            done = self._run(["lake", "env", "lean", "--run", entrypoint], timeout_s,
                             self._log("run", entrypoint), stdin=stdin, env=env)
        stderr = BANNER.sub("", done.stderr)
        return RunResult(ok=done.ok, exit_code=done.returncode, stdout=done.stdout, stderr=stderr,
                         duration_s=done.duration_s)

    LIBRARY_DIR = "Dovetail/Library/"
    SCRATCH_DIR = ".pxc-scratch"

    def _library_rel(self, rel: str) -> str:
        check_relative_lean(rel)
        if not rel.startswith(self.LIBRARY_DIR):
            raise LeanError(f"library modules must live under {self.LIBRARY_DIR}: {rel!r}")
        return rel

    def run_lean_text(self, text: str, *, files: dict[str, str] | None = None,
                      build: list[str] | tuple[str, ...] = (), timeout_s: int = 900,
                      label: str = "scratch") -> CompileResult:
        """Run a scratch Lean file (`lake env lean`) in the workspace, under the lock and limiter.

        `files` (only below `Dovetail/Library/`) are written first and `build` modules are built
        with `lake build`, so the scratch file can import them. The scratch file lives in
        `.pxc-scratch/` (not a module) and is deleted afterwards. `diagnostics` is Lean's full
        output without the limiter banner; `ok` means exit code 0 and no `sorry` warning."""
        self._require_workspace()
        for module in build:
            check_module_name(module)
        files = {self._library_rel(rel): body for rel, body in (files or {}).items()}
        scratch_rel = f"{self.SCRATCH_DIR}/{self._stamp()}-{re.sub(r'[^A-Za-z0-9_]+', '_', label)[-60:]}.lean"
        started = time.monotonic()
        with workspace_lock(self.workspace):
            for rel, body in files.items():
                self._write(rel, body)
            if build:
                built = self._build(list(build), timeout_s, label)
                if not built.ok:
                    return CompileResult(ok=False, module=label, diagnostics=(
                        "error: building imports failed\n" + filter_build_output(built.output, "Dovetail/Library/")
                    ).strip()[-8000:], log_path=built.log_path, duration_s=built.duration_s)
            scratch = self.workspace / scratch_rel
            scratch.parent.mkdir(parents=True, exist_ok=True)
            scratch.write_text(text)
            try:
                done = self._run(["lake", "env", "lean", scratch_rel], timeout_s, self._log("lean", label))
            finally:
                scratch.unlink(missing_ok=True)
            output = BANNER.sub("", done.output).replace(scratch_rel, "<check>")
        if done.timed_out:
            output += f"\nerror: timed out after {timeout_s}s"
        ok = done.ok and not SORRY.search(output)
        duration = time.monotonic() - started
        return CompileResult(ok=ok, module=label, diagnostics=output.strip(), log_path=done.log_path,
                             duration_s=round(duration, 3))

    def remove_library_files(self, rels: list[str]) -> None:
        """Delete files below `Dovetail/Library/` (a rejected contribution), under the lock."""
        rels = [self._library_rel(rel) for rel in rels]
        with workspace_lock(self.workspace):
            for rel in rels:
                (self.workspace / rel).unlink(missing_ok=True)

    def _precheck(self, package: Package, package_sha256: str, seal: SealResult) -> None:
        if digest(package) != package_sha256:
            raise LeanError("package_sha256 does not match the package")
        seal_path = Path(seal.path)
        if not seal_path.is_file() or sha256_file(seal_path) != seal.sha256:
            raise LeanError("sealed specification file is missing or its digest changed")
        manifest = package.manifest
        if manifest.get("schema") not in MANIFEST_SCHEMAS:
            raise LeanError(f"unsupported manifest schema {manifest.get('schema')!r}")
        for key in ("module", "bundle", "certificate"):
            if not isinstance(manifest.get(key), str) or not NAME.fullmatch(manifest[key]):
                raise LeanError(f"manifest {key} is not a Lean name")
        candidate_paths_ok(package.files, manifest["module"])
        if module_path(manifest["module"]) not in package.files:
            raise LeanError("the manifest module is not one of the package files")
        if package.entrypoint is not None and package.entrypoint not in package.files:
            raise LeanError("the entrypoint is not one of the package files")

    def _compile_generated(self, text: str, label: str, timeout_s: int = 600) -> CompileResult:
        """Compile a generated check module outside both parties' areas, then delete its source."""
        name = f"{CHECKS_PACKAGE}.C{uuid.uuid4().hex[:12]}"
        path = self.workspace / module_path(name)
        with workspace_lock(self.workspace):
            self._write(module_path(name), text)
        try:
            return self.compile(name, timeout_s)
        finally:
            path.unlink(missing_ok=True)

    def check_spec_format(self, spec_module: str, spec_declaration: str) -> CompileResult:
        """Is the specification stated over the executor's data format? (Compile-time; see exec_format.)"""
        check_module_name(spec_module)
        if not NAME.fullmatch(spec_declaration):
            raise LeanError(f"invalid declaration name {spec_declaration!r}")
        first = None
        for family in FAMILIES:
            done = self._compile_generated(spec_check_module("", spec_module, spec_declaration, family), spec_module)
            if done.ok:
                return done
            first = first or done
        return first

    def check_adequacy(self, spec_module: str, spec_declaration: str, properties: list[str],
                       variants: bool = False) -> CompileResult:
        """J2 (docs/design/negotiation-loop.md): compile the generated adequacy example."""
        check_module_name(spec_module)
        if not NAME.fullmatch(spec_declaration):
            raise LeanError(f"invalid declaration name {spec_declaration!r}")
        return self._compile_generated(adequacy_check_module(spec_module, spec_declaration, properties, variants),
                                       spec_module)

    def _executor_format(self, package: Package, seal: SealResult) -> tuple[bool, str | None]:
        problems = structural_problems(package, seal.declaration)
        if problems:
            return False, "executor format: " + "; ".join(problems)
        module = package.manifest["module"]
        family = family_of_io(package.io.model_dump() if package.io is not None else None) or DATA_ACCESS
        done = self._compile_generated(format_check_module("", seal.module, seal.declaration, module, family),
                                       module)
        if not done.ok:
            return False, ("executor format: the specification is not stated over the executor's data format, or "
                           "the certified bundle is not the one the entrypoint runs. " + SPEC_FORMAT_HELP
                           + "\n" + done.diagnostics[-2000:])
        return True, None

    def check_release_ceiling(self, package: Package, package_sha256: str, ceiling: ReleaseCeiling,
                              spec_declaration: str, timeout_s: int = 1800) -> CheckReceipt:
        """Compile `ceiling_check_text` against the package's files: passes iff the candidate (or its
        side module) proves `RespectsCeiling <ceiling> <candidate>.code`, the entrypoint is the canonical
        one serving that code, and the proof uses only the standard axioms. The ceiling module's source
        must be the text the owner pinned (`ceiling.source_sha256`), before and after the check."""
        started = self.clock.now()
        report: dict[str, Any] = {"ceiling": ceiling.declaration, "ceiling_module": ceiling.module}
        error: str | None = None
        log_path: str | None = None
        ok = False
        try:
            self._require_workspace()
            if digest(package) != package_sha256:
                raise LeanError("package_sha256 does not match the package")
            module = package.manifest.get("module")
            if not isinstance(module, str) or not NAME.fullmatch(module):
                raise LeanError("manifest module is not a Lean name")
            candidate_paths_ok(package.files, module)
            if module_path(module) not in package.files:
                raise LeanError("the manifest module is not one of the package files")
            if not is_executable(package):
                raise LeanError("the package is not executable, so it serves no code the ceiling could be "
                                "checked against")
            problems = structural_problems(package, spec_declaration)
            if problems:
                raise LeanError("executor format: " + "; ".join(problems))
            check_module_name(ceiling.module)
            source = self.workspace / module_path(ceiling.module)
            if not source.is_file() or sha256_file(source) != ceiling.source_sha256:
                raise LeanError(f"the ceiling module {ceiling.module} is missing or is not the text the owner "
                                f"pinned (source_sha256 {ceiling.source_sha256[:16]}...)")
            report["proof"] = proof_name(module)
            with workspace_lock(self.workspace):
                for rel, text in package.files.items():
                    self._write(rel, text)
                side = module_path(side_module(module))
                with_side = (self.workspace / side).is_file()
                report["side_module"] = side_module(module) if with_side else None
                build = [module, ceiling.module] + ([side_module(module)] if with_side else [])
                done = self.run_lean_text(ceiling_check_text(module, ceiling, with_side_module=with_side),
                                          build=build, timeout_s=timeout_s, label=f"ceiling-{module}")
                log_path = done.log_path
                for rel, text in package.files.items():
                    path = self.workspace / rel
                    if not path.is_file() or path.read_text() != text:
                        raise LeanError(f"package file {rel} changed during the ceiling check")
                if sha256_file(source) != ceiling.source_sha256:
                    raise LeanError("the ceiling module changed during the check")
            report["axioms"] = parse_axioms(done.diagnostics).get(CHECK_NAME)
            problems = [] if done.ok else ["the ceiling proof does not check:\n" + done.diagnostics[-3000:]]
            if done.ok:
                problems += axiom_problems(done.diagnostics)
            ok = not problems
            error = "; ".join(problems) or None
        except (LeanError, OSError, ValueError) as exc:
            ok, error = False, str(exc)
        report["status"] = "verified" if ok else "failed"
        receipt = CheckReceipt(kind="release-ceiling", ok=ok, request_satisfied=ok, package_sha256=package_sha256,
                               spec_seal_sha256=None, spec_source_sha256=ceiling_digest(ceiling), report=report,
                               error=error, log_path=log_path, started_at=started, finished_at=self.clock.now())
        run_dir = self.receipts_dir / "ceilings" / f"{self._stamp()}-{package_sha256[:12]}"
        run_dir.mkdir(parents=True, exist_ok=True)
        (run_dir / "receipt.json").write_text(receipt.model_dump_json(indent=2) + "\n")
        return receipt

    def _postcheck(self, package: Package, seal: SealResult) -> None:
        for rel, text in package.files.items():
            path = self.workspace / rel
            if not path.is_file() or path.read_text() != text:
                raise LeanError(f"package file {rel} changed during verification")
        if sha256_file(Path(seal.path)) != seal.sha256:
            raise LeanError("sealed specification changed during verification")

    @staticmethod
    def _judge(report: dict[str, Any], manifest: dict[str, Any], seal: SealResult) -> tuple[bool, str | None]:
        if report.get("status") != "verified":
            return False, str(report.get("error") or f"status {report.get('status')!r}")
        checks = {
            "request_satisfied": report.get("request_satisfied") is True,
            "specification_status": report.get("specification_status") == "matched",
            "specification_sha256": report.get("specification_sha256") == seal.sha256,
            "specification": report.get("specification") == seal.declaration,
            "proof_body_status": report.get("proof_body_status") == "kernel-replayed",
            "module": report.get("module") == manifest.get("module"),
            "bundle": report.get("bundle") == manifest.get("bundle"),
            "certificate": report.get("certificate") == manifest.get("certificate"),
        }
        failed = [name for name, passed in checks.items() if not passed]
        if failed:
            return False, "report does not establish the request: " + ", ".join(failed)
        return True, None
