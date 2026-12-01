"""Interface of the party-side Lean toolkit (implemented in `pxc.lean`, faked in `pxc.core.fakes`).

Everything heavy goes through here. The exchange and library never import it.

Layout inside the shared Dovetail tree, per party (agent ids are valid Lean identifiers):
    Dovetail/Exchange/Requests/<agent>/N<12hex>V<version>.lean     specs a client seals
    Dovetail/Exchange/Candidates/<agent>/N<12hex>R<round>.lean     packages a provider authors
A party may only write below its own two directories; `materialize` enforces that.
"""
from __future__ import annotations

from pathlib import Path
from typing import Any, Literal, Protocol

from .models import CheckReceipt, CompileResult, ExecutableBuild, Package, ReleaseCeiling, RunResult, SealResult

Area = Literal["Requests", "Candidates"]


def neg_token(neg_id: str) -> str:
    """ng_0123456789ab -> N0123456789ab (a Lean identifier component)."""
    return "N" + neg_id.removeprefix("ng_")


def module_prefix(agent_id: str, area: Area) -> str:
    return f"Dovetail.Exchange.{area}.{agent_id}"


def relative_dir(agent_id: str, area: Area) -> str:
    return f"Dovetail/Exchange/{area}/{agent_id}"


def spec_module(agent_id: str, neg_id: str, version: int) -> str:
    return f"{module_prefix(agent_id, 'Requests')}.{neg_token(neg_id)}V{version}"


def candidate_module(agent_id: str, neg_id: str, round_: int) -> str:
    return f"{module_prefix(agent_id, 'Candidates')}.{neg_token(neg_id)}R{round_}"


def module_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


class LeanError(RuntimeError):
    pass


class LeanToolkit(Protocol):
    workspace: Path

    def materialize(self, agent_id: str, area: Area, files: dict[str, str]) -> list[Path]:
        """Write files (paths relative to the Dovetail tree) after checking they lie under the
        agent's own area directory and end in `.lean`. Raises LeanError otherwise."""
        ...

    def compile(self, module: str, timeout_s: int = 600) -> CompileResult:
        """`lake env lean` the module's file through the resource limiter."""
        ...

    def seal_spec(self, module: str, declaration: str, out_path: Path) -> SealResult:
        """Run Dovetail's scripts/specification.py; never overwrites `out_path`."""
        ...

    def check_request(self, package: Package, package_sha256: str, seal: SealResult,
                      spec_source_sha256: str, timeout_s: int = 3600) -> CheckReceipt:
        """Write the package manifest, run `dovetail.py check-request --json` against the sealed
        spec and its digest, and return a receipt bound to both digests."""
        ...

    def check_spec_format(self, spec_module: str, spec_declaration: str) -> CompileResult:
        """Whether the spec is stated over the executor's data format (`pxc.core.exec_format`)."""
        ...

    def check_release_ceiling(self, package: Package, package_sha256: str, ceiling: ReleaseCeiling,
                              spec_declaration: str, timeout_s: int = 1800) -> CheckReceipt:
        """Whether the code the package's canonical entrypoint serves provably reveals at most the
        owner's ceiling (`pxc.core.release_ceiling`). Returns a `release-ceiling` receipt bound to
        `package_sha256` and `digest(ceiling)`."""
        ...

    def check_adequacy(self, spec_module: str, spec_declaration: str, properties: list[str]) -> CompileResult:
        """J2: whether the sealed spec provably implies the owner's required properties
        (`pxc.core.exec_format.adequacy_check_module`)."""
        ...

    def run_entrypoint(self, entrypoint: str, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        """`lake env lean --run <entrypoint>` through the limiter, feeding stdin."""
        ...

    def build_executable(self, package: Package, package_sha256: str, timeout_s: int = 3600) -> ExecutableBuild:
        """Compile the package's entrypoint to a native executable and audit its compiled code from
        `main`: no `extern`, `implemented_by` or `unsafe` code outside the Lean core, Lean core from
        the toolchain, standard axioms only. Reuses an earlier build of the same package."""
        ...

    def run_executable(self, build: ExecutableBuild, stdin: str, timeout_s: int = 600,
                       env: dict[str, Any] | None = None) -> RunResult:
        """Run an audited executable through the limiter, feeding stdin. Refuses a binary whose
        digest is no longer the audited one."""
        ...
