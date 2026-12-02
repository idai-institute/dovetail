"""The toolkit of a party that runs without Lean (`lean = "none"` in its agent TOML).

Such a client has no Dovetail checkout and checks no proofs itself. It keeps the files it states
(library specs) so its owner can read them, and every Lean operation raises `LeanError`. Its gateway
therefore accepts only packages its trusted library vouches for (the library-trust receipt): it can
refuse more than a client with Lean, never accept more.
"""
from __future__ import annotations

from pathlib import Path

from .lean_api import Area, LeanError, relative_dir
from .models import CheckReceipt, CompileResult, ExecutableBuild, Package, ReleaseCeiling, RunResult, SealResult

NO_LEAN = ('this party runs without Lean (lean = "none" in its agent TOML), so it cannot compile or check '
           "proofs; only packages the trusted library vouches for can be accepted")


class NoLeanToolkit:
    def __init__(self, workspace: Path):
        self.workspace = Path(workspace)

    def materialize(self, agent_id: str, area: Area, files: dict[str, str]) -> list[Path]:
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

    def compile(self, module: str, timeout_s: int = 600) -> CompileResult:
        return CompileResult(ok=False, module=module, diagnostics=NO_LEAN)

    def seal_spec(self, module: str, declaration: str, out_path: Path) -> SealResult:
        raise LeanError(NO_LEAN)

    def check_request(self, package: Package, package_sha256: str, seal: SealResult,
                      spec_source_sha256: str, timeout_s: int = 3600) -> CheckReceipt:
        raise LeanError(NO_LEAN)

    def check_spec_format(self, spec_module: str, spec_declaration: str) -> CompileResult:
        return CompileResult(ok=False, module=spec_module, diagnostics=NO_LEAN)

    def check_release_ceiling(self, package: Package, package_sha256: str, ceiling: ReleaseCeiling,
                              spec_declaration: str, timeout_s: int = 1800) -> CheckReceipt:
        raise LeanError(NO_LEAN)

    def check_adequacy(self, spec_module: str, spec_declaration: str, properties: list[str]) -> CompileResult:
        return CompileResult(ok=False, module=spec_module, diagnostics=NO_LEAN)

    def run_entrypoint(self, entrypoint: str, stdin: str, timeout_s: int = 600,
                       env: dict | None = None) -> RunResult:
        raise LeanError(NO_LEAN)

    def build_executable(self, package: Package, package_sha256: str, timeout_s: int = 3600) -> ExecutableBuild:
        raise LeanError(NO_LEAN)

    def run_executable(self, build: ExecutableBuild, stdin: str, timeout_s: int = 600,
                       env: dict | None = None) -> RunResult:
        raise LeanError(NO_LEAN)
