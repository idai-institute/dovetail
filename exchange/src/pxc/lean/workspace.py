"""Create and maintain the shared checking tree `work/dovetail` (`pxc setup-dovetail`).

Steps (each idempotent):
1. clone the pinned library commit (`library_commit`) of the repository into `work/dovetail`
   (`git clone --shared`, detached HEAD); the repository checkout itself is never touched;
2. populate `.lake` by a plain recursive copy of the repository root's `.lake` whose
   Lake pins (lake-manifest.json, lean-toolchain, lakefile.lean) are byte-identical; otherwise
   fall back to `lake exe cache get` (mathlib oleans only, much slower to finish);
3. sync our `lean/Dovetail/Exchange/**` into the tree (never deleting party areas
   `Dovetail/Exchange/Requests/*` and `Dovetail/Exchange/Candidates/*`);
4. build the needed modules and the `dovetail-audit` executable through the limiter.
"""
from __future__ import annotations

import filecmp
import hashlib
import json
import os
import shutil
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path

from pxc.core.config import PROJECT_ROOT, dovetail_source, dovetail_workspace, library_commit

from .lock import workspace_lock
from .runner import Completed, limited, run

PINNED_FILES = ("lake-manifest.json", "lean-toolchain", "lakefile.lean")
PARTY_AREAS = ("Requests", "Candidates")
SYNC_RECORD = ".pxc-sync.json"  # keep: not a .lean file, so outside Dovetail's source fingerprint
LEAN_SOURCES = PROJECT_ROOT / "lean"

# keep: Modules our toolkit and catalog need compiled in `.lake/build` (fixtures included: tests use them).
EXCHANGE_MODULES = (
    "Dovetail.Exchange.DataAccess.Basic",
    "Dovetail.Exchange.DataAccess",
    "Dovetail.Exchange.DataAccess.Exec",
    "Dovetail.Exchange.DataAccess.Format",
    "Dovetail.Exchange.DataAccess.Capability",
    "Dovetail.Exchange.DataAccess.Policy",
    "Dovetail.Exchange.DataAccess.Policies.GroupMean",
    "Dovetail.Exchange.DataAccess.Differential",
    "Dovetail.Exchange.Reference.Projection",
    "Dovetail.Exchange.Fixtures.Spec",
    "Dovetail.Exchange.Fixtures.Leaky",
    "Dovetail.Exchange.Fixtures.ModelSwap",
    "Dovetail.Exchange.Auction.Basic",
    "Dovetail.Exchange.Auction.Spec",
    "Dovetail.Exchange.Auction.Exec",
    "Dovetail.Exchange.Auction.Format",
    "Dovetail.Exchange.Auction.Reference",
    "Dovetail.Exchange.Auction.Mutants",
    "Dovetail.Exchange.Auction.Groves",
    "Dovetail.Exchange.Auction.Batch",
    "Dovetail.Exchange.Auction.Variants",
    "Dovetail.Exchange.Auction.Goals",
    "Dovetail.Exchange.Auction.GoalSpec",
    "Dovetail.Exchange.Auction.GoalSpecCheck",
    "Dovetail.Exchange.Combinatorial.Basic",
    "Dovetail.Exchange.Combinatorial.Spec",
    "Dovetail.Exchange.Combinatorial.Exec",
    "Dovetail.Exchange.Combinatorial.Format",
    "Dovetail.Exchange.Combinatorial.Reference",
)
BASE_TARGETS = ("dovetail-audit", "Dovetail.Protocol.Verification")


def lake_source() -> Path:
    """The Dovetail checkout whose built `.lake` we copy: the repository root (read-only; never modified)."""
    return Path(os.environ.get("PXC_DOVETAIL_LAKE_SOURCE", PROJECT_ROOT.parent))


def receipts_root(workspace: Path | None = None) -> Path:
    workspace = Path(workspace or dovetail_workspace())
    return workspace.parent / "receipts"


def executables_root(workspace: Path | None = None) -> Path:
    """Where agreed packages are built into native executables, one Lake package per package digest
    (`pxc.lean.native`). Outside the workspace, so Dovetail's source fingerprint never sees it."""
    workspace = Path(workspace or dovetail_workspace()).resolve()
    identity = hashlib.sha256(str(workspace).encode()).hexdigest()
    return workspace.parent / "exec" / identity


@dataclass
class Step:
    name: str
    seconds: float
    ok: bool = True
    detail: str = ""


@dataclass
class SetupReport:
    workspace: str
    commit: str = ""
    steps: list[Step] = field(default_factory=list)

    def add(self, name: str, start: float, ok: bool = True, detail: str = "") -> Step:
        step = Step(name, round(time.monotonic() - start, 2), ok, detail)
        self.steps.append(step)
        return step

    def as_dict(self) -> dict:
        return {"workspace": self.workspace, "commit": self.commit,
                "steps": [step.__dict__ for step in self.steps]}


class SetupError(RuntimeError):
    pass


def _git(*args: str, cwd: Path | None = None) -> str:
    result = subprocess.run(["git", *args], cwd=cwd, text=True, capture_output=True)
    if result.returncode:
        raise SetupError(f"git {' '.join(args)} failed: {result.stderr.strip()}")
    return result.stdout.strip()


def pinned_commit(source: Path) -> str:
    try:
        return library_commit(source)
    except RuntimeError as error:
        raise SetupError(str(error)) from error


def clone(source: Path, workspace: Path, commit: str) -> str:
    """Clone `source` at `commit` into `workspace` (shared object store, detached HEAD)."""
    if not (workspace / ".git").exists():
        workspace.parent.mkdir(parents=True, exist_ok=True)
        _git("clone", "--quiet", "--shared", "--no-checkout", str(source), str(workspace))
        _git("-C", str(workspace), "checkout", "--quiet", "--detach", commit)
        return "cloned"
    head = _git("-C", str(workspace), "rev-parse", "HEAD")
    if head != commit:
        raise SetupError(f"{workspace} is at {head}, expected pinned {commit}; move it aside and rerun")
    return "present"


def pins_match(a: Path, b: Path) -> bool:
    return all((a / name).is_file() and (b / name).is_file()
               and filecmp.cmp(a / name, b / name, shallow=False) for name in PINNED_FILES)


def populate_lake(workspace: Path, sibling: Path, timeout_s: float = 7200) -> str:
    """Copy (not hard-link) the sibling `.lake`; fall back to `lake exe cache get`."""
    target = workspace / ".lake"
    source = sibling / ".lake"
    if target.resolve() == source.resolve() or (
            target.exists() and source.exists() and target.samefile(source)):
        raise SetupError("workspace .lake shares the source cache; move the workspace cache aside and rerun")
    if (target / "packages" / "mathlib").is_dir():
        return "present"
    if (sibling / ".lake" / "packages" / "mathlib").is_dir() and pins_match(sibling, workspace):
        partial = workspace / ".lake.partial"
        if partial.is_symlink():
            partial.unlink()
        elif partial.exists():
            shutil.rmtree(partial)
        # keep: cp -a preserves a top-level symlink, which would make workspace builds mutate the source cache.
        result = subprocess.run(["cp", "-a", str(source.resolve()), str(partial)],
                                text=True, capture_output=True)
        if result.returncode:
            raise SetupError(f"copying {sibling / '.lake'} failed: {result.stderr.strip()}")
        partial.rename(target)
        return f"copied from {sibling / '.lake'}"
    with workspace_lock(workspace):
        done = run(limited(["lake", "exe", "cache", "get"]), cwd=workspace, timeout_s=timeout_s)
    if not done.ok:
        raise SetupError("lake exe cache get failed:\n" + done.output[-4000:])
    return "lake exe cache get (pins differ or no sibling .lake)"


def _digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sync_exchange(workspace: Path, sources: Path = LEAN_SOURCES) -> dict[str, list[str]]:
    """Mirror `sources/Dovetail/Exchange/**` into the workspace; idempotent.

    Only files we previously synced (recorded in `.pxc-sync.json`) are ever deleted, and never
    anything under the party areas `Dovetail/Exchange/{Requests,Candidates}/`.
    """
    src_root = sources / "Dovetail" / "Exchange"
    dst_root = workspace / "Dovetail" / "Exchange"
    record_path = workspace / SYNC_RECORD
    previous = set(json.loads(record_path.read_text())["files"]) if record_path.is_file() else set()
    current: list[str] = []
    changed: list[str] = []
    with workspace_lock(workspace):
        for path in sorted(src_root.rglob("*.lean")):
            rel = path.relative_to(sources).as_posix()
            if rel.split("/")[2] in PARTY_AREAS:
                raise SetupError(f"lean/ must not contain party areas: {rel}")
            current.append(rel)
            dest = workspace / rel
            if dest.is_file() and _digest(dest) == _digest(path):
                continue
            dest.parent.mkdir(parents=True, exist_ok=True)
            tmp = dest.with_suffix(".lean.pxc-tmp")
            shutil.copyfile(path, tmp)
            os.replace(tmp, dest)
            changed.append(rel)
        removed = []
        for rel in sorted(previous - set(current)):
            parts = rel.split("/")
            if len(parts) > 2 and parts[2] in PARTY_AREAS:
                continue
            stale = workspace / rel
            if stale.is_file():
                stale.unlink()
                removed.append(rel)
        dst_root.mkdir(parents=True, exist_ok=True)
        for area in PARTY_AREAS:
            (dst_root / area).mkdir(exist_ok=True)
        record_path.write_text(json.dumps({"files": current}, indent=2) + "\n")
    return {"changed": changed, "removed": removed, "files": current}


def build(workspace: Path, targets: list[str] | tuple[str, ...], timeout_s: float = 7200,
          log_dir: Path | None = None) -> Completed:
    """`lake build TARGETS...` through the limiter, under the workspace lock."""
    log = (log_dir / f"build-{int(time.time())}.log") if log_dir else None
    with workspace_lock(workspace):
        return run(limited(["lake", "build", *targets]), cwd=workspace, timeout_s=timeout_s,
                   log_path=log)


def setup(workspace: Path | None = None, source: Path | None = None, sibling: Path | None = None,
          do_build: bool = True, extra_targets: tuple[str, ...] = (), timeout_s: float = 7200,
          echo=print, exchange_targets: tuple[str, ...] = EXCHANGE_MODULES) -> SetupReport:
    workspace = Path(workspace or dovetail_workspace()).resolve()
    source = Path(source or dovetail_source()).resolve()
    sibling = Path(sibling or lake_source()).resolve()
    report = SetupReport(workspace=str(workspace))
    logs = receipts_root(workspace) / "setup"
    logs.mkdir(parents=True, exist_ok=True)

    start = time.monotonic()
    report.commit = pinned_commit(source)
    state = clone(source, workspace, report.commit)
    echo(f"clone: {state} at {report.commit} ({report.add('clone', start, detail=state).seconds}s)")

    start = time.monotonic()
    if (sibling / ".lake").is_dir() and not pins_match(sibling, workspace):
        echo(f"lake pins of {sibling} differ from the pinned commit; not copying its .lake")
    state = populate_lake(workspace, sibling, timeout_s)
    echo(f".lake: {state} ({report.add('lake', start, detail=state).seconds}s)")

    start = time.monotonic()
    synced = sync_exchange(workspace)
    echo(f"sync: {len(synced['changed'])} changed, {len(synced['removed'])} removed "
         f"({report.add('sync', start, detail=json.dumps(synced['changed'])).seconds}s)")

    if do_build:
        targets = list(dict.fromkeys((*BASE_TARGETS, *exchange_targets, *extra_targets)))
        echo(f"build: checking {len(targets)} requested targets in one Lake invocation")
        start = time.monotonic()
        done = build(workspace, targets, timeout_s, log_dir=logs)
        step = report.add("build Dovetail and Exchange modules", start, done.ok, done.log_path or "")
        echo(f"build: {'ok' if done.ok else 'FAILED'} ({step.seconds}s) log={done.log_path}")
        if not done.ok:
            echo(done.output[-6000:])
    (logs / "last-setup.json").write_text(json.dumps(report.as_dict(), indent=2) + "\n")
    return report
