"""Prepare private build caches for pinned library snapshots under the proof limiter."""
from __future__ import annotations

import fcntl
import os
import shutil
import sys
import tempfile
from pathlib import Path

from pxc.core.config import dovetail_source

from .encoding import digest
from .errors import require
from .library_sources import inventory
from .process import run
from .sandbox import proof_lock_path


def limiter_path():
    bundled = Path(__file__).with_name("resource_limited_run.py")
    path = bundled if bundled.is_file() else dovetail_source() / "scripts/resource_limited_run.py"
    require(path.is_file(), "resource_limiter_missing", "The installed Dovetail package does not contain its proof resource limiter.")
    return path


def closed_cache(source):
    return all(not path.is_symlink() or path.resolve().is_relative_to(source)
               for directory, children, files in os.walk(source, followlinks=False)
               for name in [*children, *files] for path in [Path(directory) / name])


def copy_cache(source, target, executable_targets=None):
    require(closed_cache(source), "library_cache_unsafe", "Dependency caches with external symbolic links cannot be reused.")
    immutable = (".olean", ".olean.server", ".olean.private", ".ilean", ".c")
    for directory, children, files in os.walk(source, followlinks=False):
        relative = Path(directory).relative_to(source)
        output = target / relative
        output.mkdir(parents=True, exist_ok=True)
        for name in children:
            path = Path(directory) / name
            if path.is_symlink():
                (output / name).symlink_to(os.path.relpath(target / path.resolve().relative_to(source), output), target_is_directory=True)
        children[:] = [name for name in children if not (Path(directory) / name).is_symlink()]
        for name in files:
            if relative == Path("build/bin") and executable_targets is not None and not any(
                    name == item or name.startswith(item + ".") for item in executable_targets):
                continue
            path, destination = Path(directory) / name, output / name
            if path.is_symlink():
                destination.symlink_to(os.path.relpath(target / path.resolve().relative_to(source), output))
            elif "build" in relative.parts and name.endswith(immutable) and source.stat().st_dev == target.stat().st_dev:
                # keep: pinned Lake's Module.buildLean unlinks these outputs before rebuilding.
                # Traces and mutable linker outputs remain private.
                os.link(path, destination)
            else:
                shutil.copy2(path, destination)


def prepare_tree(repository, cache_source, targets):
    target = repository / ".lake"
    require(not target.is_symlink(), "library_cache_unsafe", "Installed libraries cannot share a mutable Lake cache.")
    if not target.exists() and cache_source is not None and (cache_source / ".lake/packages/mathlib").is_dir():
        matching = all((repository / name).read_bytes() == (cache_source / name).read_bytes()
                       for name in ("lean-toolchain", "lake-manifest.json", "lakefile.lean"))
        if matching and closed_cache((cache_source / ".lake").resolve()):
            with tempfile.TemporaryDirectory(prefix=".cache-", dir=repository) as temporary:
                partial = Path(temporary) / "lake"
                partial.mkdir()
                copy_cache((cache_source / ".lake").resolve(), partial, targets)
                partial.rename(target)
    commands = [] if (target / "packages/mathlib").is_dir() else [["lake", "exe", "cache", "get"]]
    commands.append(["lake", "build", *targets])
    for arguments in commands:
        result = run([sys.executable, str(limiter_path()), "--", *arguments], cwd=repository,
                     timeout=7200, output_limit=8_388_608)
        require(result["returncode"] == 0, "library_build_failed", "Library preparation failed within its resource limits.",
                command=arguments, diagnostics=result["stderr"][-2000:] + result["stdout"][-4000:])


def prepare(repository: Path, cache_source: Path | None = None, *, ethereum=False):
    before = digest(inventory(repository))
    with open(proof_lock_path(), "a+") as owned:
        fcntl.flock(owned, fcntl.LOCK_EX)
        prepare_tree(repository, cache_source, ["dovetail-audit", "dovetail-node-core",
                     "Dovetail.Consensus.UnanimousBallot", "Dovetail.Runtime.ProjectionProof"])
        if ethereum:
            prepare_tree(repository / "ethereum", cache_source / "ethereum" if cache_source else None,
                         ["DovetailEthereum.Audit"])
        require(digest(inventory(repository)) == before, "library_source_changed", "Preparing build dependencies changed pinned source inputs.")
    return {"state": "prepared", "repository": str(repository), "ethereum": ethereum, "project_verification": "not_run"}
