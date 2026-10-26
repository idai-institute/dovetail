"""Where Lean files go in the shared Dovetail tree, and how a party checks another party's files.

Module names embed the author's area (`Requests/<client>/N…V<v>`, `Candidates/<provider>/N…R<r>`),
so a verifier cannot re-home the files under its own directory: Lean would see different modules and
the digests would no longer describe what is checked. Instead, a gateway that must check foreign files
(a client verifying a package, a provider sealing the client's spec for a self-check) places them
**at their own paths**, under these rules:

1. Only after the caller has confirmed the content hashes to the digest recorded on the exchange.
2. Only `.lean` files strictly below the owner's `relative_dir(owner, area)`; no `..`, no absolute
   paths, no symlinks anywhere on the way (the toolkit's `materialize(owner, area, …)` re-checks).
3. Missing files are written; identical files are left alone; a file that exists with different
   content is NEVER overwritten (it belongs to the other party) and the placement fails.
4. After the Lean call, `assert_unchanged` re-reads every file; if one changed meanwhile (another
   party writing into the shared tree), the result is discarded.

On separate machines rule 3 never triggers: the verifier's tree simply lacks the foreign files.
"""
from __future__ import annotations

import re
from pathlib import Path, PurePosixPath

from ..core.lean_api import Area, LeanToolkit, relative_dir


class PlacementError(RuntimeError):
    pass


def check_paths(owner: str, area: Area, paths: list[str]) -> None:
    root = relative_dir(owner, area)
    for rel in paths:
        parts = PurePosixPath(rel).parts
        if (PurePosixPath(rel).is_absolute() or ".." in parts or "\\" in rel or not rel.endswith(".lean")
                or not rel.startswith(root + "/") or len(parts) <= len(PurePosixPath(root).parts)):
            raise PlacementError(f"{rel!r} is not a .lean file below {root}/")


def _safe_path(workspace: Path, owner: str, area: Area, rel: str) -> Path:
    base = workspace / relative_dir(owner, area)
    path = workspace / rel
    probe = workspace
    for part in PurePosixPath(rel).parts:
        probe = probe / part
        if probe.is_symlink():
            raise PlacementError(f"{rel!r}: {probe} is a symlink; refusing to follow it")
    if base.exists() and not path.resolve().is_relative_to(base.resolve()):
        raise PlacementError(f"{rel!r} resolves outside {base}")
    return path


def normalize_own_path(agent: str, area: Area, path: str) -> str:
    """Accept `X.lean`, `mine/X.lean` or `Dovetail/Exchange/<area>/<agent>/X.lean`."""
    root = relative_dir(agent, area)
    rel = path.strip().removeprefix("./")
    rel = rel.removeprefix("mine/")
    if not rel.startswith("Dovetail/"):
        rel = f"{root}/{rel}"
    check_paths(agent, area, [rel])
    return rel


def place_verified(lean: LeanToolkit, owner: str, area: Area, files: dict[str, str]) -> list[str]:
    """Place foreign files whose digest the caller has already verified. Returns the paths written."""
    check_paths(owner, area, list(files))
    missing: dict[str, str] = {}
    for rel, text in files.items():
        path = _safe_path(lean.workspace, owner, area, rel)
        if path.exists():
            if path.read_text() != text:
                raise PlacementError(
                    f"{rel} already exists in the shared tree with different content; it belongs to "
                    f"{owner!r} and is not overwritten. The files on disk do not match the digest on the "
                    "exchange, so this check cannot run here.")
        else:
            missing[rel] = text
    if missing:
        lean.materialize(owner, area, missing)
    return sorted(missing)


def assert_unchanged(lean: LeanToolkit, owner: str, area: Area, files: dict[str, str]) -> None:
    for rel, text in files.items():
        path = _safe_path(lean.workspace, owner, area, rel)
        if not path.is_file() or path.read_text() != text:
            raise PlacementError(f"{rel} changed while it was being checked; the result was discarded")


def collect_own(lean: LeanToolkit, agent: str, area: Area, token: str) -> dict[str, str]:
    """Files of one spec version / package round in the agent's own area: `<token>.lean`, helper
    modules `<token><X>….lean` and anything under a directory `<token><X>…/`, where X is not a digit
    (so `N…V1` does not pick up `N…V12`)."""
    base = lean.workspace / relative_dir(agent, area)
    pattern = re.compile(rf"^{re.escape(token)}(?:[^0-9].*)?$")
    files: dict[str, str] = {}
    if not base.is_dir():
        return files
    for path in sorted(base.rglob("*.lean")):
        inner = path.relative_to(base)
        name = inner.parts[0] if len(inner.parts) > 1 else inner.stem
        if path.is_symlink() or not pattern.match(name):
            continue
        files[path.relative_to(lean.workspace).as_posix()] = path.read_text()
    return files
