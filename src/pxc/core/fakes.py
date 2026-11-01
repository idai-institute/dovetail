"""Test doubles shared across areas, so no test except `tests/lean` ever runs Lean."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .clock import Clock, SystemClock
from .digest import sha256_text
from .exec_format import is_executable, structural_problems
from .lean_api import Area, LeanError, module_path, relative_dir
from .models import CheckReceipt, CompileResult, Package, RunResult, SealResult


class FakeLeanToolkit:
    """Behaves like `pxc.lean.LeanToolkit` but only writes files and returns scripted results.

    - `compile` fails for files containing `sorry` or the marker `FAKE_COMPILE_ERROR`.
    - `check_request` fails when any package file contains `FAKE_LEAK` (stand-in for a package
      whose proof does not meet the sealed spec) or `sorry`.
    - `run_entrypoint` echoes stdin wrapped as JSON unless `run_outputs[entrypoint]` is set.
    """

    def __init__(self, workspace: Path, clock: Clock | None = None):
        self.workspace = Path(workspace)
        self.clock = clock or SystemClock()
        self.calls: list[tuple[str, Any]] = []
        self.run_outputs: dict[str, str] = {}

    def materialize(self, agent_id: str, area: Area, files: dict[str, str]) -> list[Path]:
        self.calls.append(("materialize", (agent_id, area, sorted(files))))
        root = relative_dir(agent_id, area) + "/"
        written = []
        for rel, text in files.items():
            if ".." in Path(rel).parts or Path(rel).is_absolute() or not rel.startswith(root) \
                    or not rel.endswith(".lean"):
                raise LeanError(f"{rel!r} is outside {root}")
            path = self.workspace / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            written.append(path)
        return written

    def _text(self, module: str) -> str:
        path = self.workspace / (module.replace(".", "/") + ".lean")
        return path.read_text() if path.is_file() else ""

    def compile(self, module: str, timeout_s: int = 600) -> CompileResult:
        self.calls.append(("compile", module))
        text = self._text(module)
        bad = (not text) or "sorry" in text or "FAKE_COMPILE_ERROR" in text
        return CompileResult(ok=not bad, module=module,
                             diagnostics="error: fake compile failure" if bad else "")

    def seal_spec(self, module: str, declaration: str, out_path: Path) -> SealResult:
        self.calls.append(("seal_spec", (module, declaration)))
        out_path = Path(out_path)
        if out_path.exists():
            raise LeanError(f"refusing to overwrite {out_path}")
        body = json.dumps({"schema": "dovetail-specification-v1", "module": module,
                           "declaration": declaration, "source": sha256_text(self._text(module))},
                          sort_keys=True)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(body)
        return SealResult(module=module, declaration=declaration, path=str(out_path),
                          sha256=sha256_text(body), local_modules=[module])

    def check_request(self, package: Package, package_sha256: str, seal: SealResult,
                      spec_source_sha256: str, timeout_s: int = 3600) -> CheckReceipt:
        self.calls.append(("check_request", package_sha256))
        start = self.clock.now()
        leaky = any("FAKE_LEAK" in t or "sorry" in t for t in package.files.values())
        format_problems = structural_problems(package, seal.declaration) if is_executable(package) else []
        if format_problems and not leaky:
            return CheckReceipt(kind="check-request", ok=False, request_satisfied=False,
                                package_sha256=package_sha256, spec_seal_sha256=seal.sha256,
                                spec_source_sha256=spec_source_sha256,
                                report={"status": "verified", "executor_format": "violated"},
                                error="executor format: " + "; ".join(format_problems),
                                started_at=start, finished_at=self.clock.now())
        report = {"status": "failed" if leaky else "verified",
                  "specification_status": "self-declared" if leaky else "matched",
                  "request_satisfied": not leaky, "specification_sha256": seal.sha256}
        return CheckReceipt(kind="check-request", ok=not leaky, request_satisfied=not leaky,
                            package_sha256=package_sha256, spec_seal_sha256=seal.sha256,
                            spec_source_sha256=spec_source_sha256, report=report,
                            error="fake: requirement mismatch" if leaky else None,
                            started_at=start, finished_at=self.clock.now())

    def check_spec_format(self, spec_module: str, spec_declaration: str) -> CompileResult:
        """Fake: the spec is off-format iff its source says FAKE_OFF_FORMAT."""
        self.calls.append(("check_spec_format", spec_module))
        path = self.workspace / module_path(spec_module)
        off = path.is_file() and "FAKE_OFF_FORMAT" in path.read_text()
        return CompileResult(ok=not off, module=spec_module,
                             diagnostics="fake: not on the executor format" if off else "")

    def run_entrypoint(self, entrypoint: str, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        self.calls.append(("run_entrypoint", entrypoint))
        out = self.run_outputs.get(entrypoint, json.dumps({"echo": stdin}))
        return RunResult(ok=True, exit_code=0, stdout=out, stderr="")
