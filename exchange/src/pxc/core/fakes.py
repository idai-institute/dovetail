"""Test doubles shared across areas, so no test except `tests/lean` ever runs Lean."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .clock import Clock, SystemClock
from .digest import sha256_text
from .exec_format import is_executable, structural_problems
from .lean_api import Area, LeanError, module_path, relative_dir
from .models import CheckReceipt, CompileResult, ExecutableBuild, Package, ReleaseCeiling, RunResult, SealResult
from .release_ceiling import PROOF_NAME, ceiling_digest, proof_name, side_module


class FakeLeanToolkit:
    """Behaves like `pxc.lean.LeanToolkit` but only writes files and returns scripted results.

    - `compile` fails for files containing `sorry` or the marker `FAKE_COMPILE_ERROR`.
    - `check_request` fails when any package file contains `FAKE_LEAK` (stand-in for a package
      whose proof does not meet the sealed spec) or `sorry`.
    - `check_release_ceiling` passes iff a package file (or the side module) states `respectsCeiling` and
      none contains `sorry` or `FAKE_CEILING_VIOLATION`.
    - `run_entrypoint` echoes stdin wrapped as JSON unless `run_outputs[entrypoint]` is set.
    - `build_executable` fails when the entrypoint is missing or contains `FAKE_AUDIT_FAILURE`;
      `run_executable` behaves like `run_entrypoint` on the build's entrypoint.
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

    def check_adequacy(self, spec_module: str, spec_declaration: str, properties: list[str]) -> CompileResult:
        """Fake: adequate iff every required property name appears in the spec's source text."""
        self.calls.append(("check_adequacy", spec_module))
        path = self.workspace / module_path(spec_module)
        text = path.read_text() if path.is_file() else ""
        missing = [p for p in properties if f'"{p}"' not in text]
        return CompileResult(ok=not missing, module=spec_module,
                             diagnostics=f"fake: the spec does not imply {missing}" if missing else "")

    def check_release_ceiling(self, package: Package, package_sha256: str, ceiling: ReleaseCeiling,
                              spec_declaration: str, timeout_s: int = 1800) -> CheckReceipt:
        """Fake: passes iff the package is on the executor format, a package file (or the provider's side
        module `<candidate>Ceiling` in the fake tree) states `respectsCeiling`, and no such text contains
        `sorry` or the marker `FAKE_CEILING_VIOLATION`. If the ceiling's module file exists in the fake
        tree, its sha256 must equal `ceiling.source_sha256`."""
        self.calls.append(("check_release_ceiling", package_sha256))
        start = self.clock.now()
        module = package.manifest.get("module", "")
        texts = list(package.files.values())
        side = self.workspace / module_path(side_module(module)) if module else None
        if side is not None and side.is_file() and module_path(side_module(module)) not in package.files:
            texts.append(side.read_text())
        problems = structural_problems(package, spec_declaration) if is_executable(package) else [
            "the package is not executable, so it serves no code the ceiling could be checked against"]
        source = self.workspace / module_path(ceiling.module)
        if source.is_file() and sha256_text(source.read_text()) != ceiling.source_sha256:
            problems.append(f"the ceiling module {ceiling.module} is not the text the owner pinned")
        if not any(PROOF_NAME in t for t in texts):
            problems.append(f"no `{proof_name(module)}` proof in the package or its side module")
        elif any("sorry" in t or "FAKE_CEILING_VIOLATION" in t for t in texts):
            problems.append("fake: the ceiling proof does not check")
        return CheckReceipt(kind="release-ceiling", ok=not problems, request_satisfied=not problems,
                            package_sha256=package_sha256, spec_seal_sha256=None,
                            spec_source_sha256=ceiling_digest(ceiling),
                            report={"status": "failed" if problems else "verified", "ceiling": ceiling.declaration,
                                    "proof": proof_name(module), "fake": True},
                            error="; ".join(problems) or None, started_at=start, finished_at=self.clock.now())

    def run_entrypoint(self, entrypoint: str, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        self.calls.append(("run_entrypoint", entrypoint))
        out = self.run_outputs.get(entrypoint, json.dumps({"echo": stdin}))
        return RunResult(ok=True, exit_code=0, stdout=out, stderr="")

    def build_executable(self, package: Package, package_sha256: str, timeout_s: int = 3600) -> ExecutableBuild:
        self.calls.append(("build_executable", package_sha256))
        entry = package.entrypoint or ""
        text = package.files.get(entry, "")
        if not text or "FAKE_AUDIT_FAILURE" in text:
            return ExecutableBuild(ok=False, package_sha256=package_sha256, entrypoint=entry,
                                   diagnostics="fake: the compiled-code audit failed")
        return ExecutableBuild(ok=True, package_sha256=package_sha256, entrypoint=entry,
                               path=f"fake-exec/{package_sha256}", sha256=sha256_text(text), architecture="fake",
                               audit={"status": "verified", "fake": True})

    def run_executable(self, build: ExecutableBuild, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        """Runs the build's entrypoint as `run_entrypoint` does, so scripted outputs apply."""
        self.calls.append(("run_executable", build.sha256))
        return self.run_entrypoint(build.entrypoint, stdin, timeout_s, env)
