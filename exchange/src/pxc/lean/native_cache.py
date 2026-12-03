"""Private, authenticated reuse of an exact locally audited native executable.

Cached executables do not consume the current compiled Lean objects. Their bytes,
source inputs, dependency sources, verifier and configuration must still match.
Negotiation approval and the proof that a package meets a request remain separate.
"""
from __future__ import annotations

import hashlib
import hmac
import json
import os
import platform
import secrets
import stat
import subprocess
from pathlib import Path

from pxc.core.digest import digest
from pxc.core.models import ExecutableBuild, Package

from . import native
from .runner import lean_env


def file_hash(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def sources(root: Path) -> list[Path]:
    paths = []
    seen = set()
    for directory, children, files in os.walk(root, followlinks=True):
        resolved = Path(directory).resolve()
        if resolved in seen:
            children.clear()
            continue
        seen.add(resolved)
        children[:] = [name for name in children if name not in {".git", ".lake"}]
        paths += [Path(directory) / name for name in files
                  if name.endswith(".lean") or name in {"lakefile.toml", "lake-manifest.json", "lean-toolchain"}]
    return paths


def toolchain(workspace: Path) -> list[Path]:
    try:
        result = subprocess.run(["elan", "which", "lean"], cwd=workspace, env=lean_env(),
                                text=True, capture_output=True, timeout=10, check=True)
    except (subprocess.SubprocessError, OSError) as error:
        raise OSError("cannot fingerprint the pinned Lean toolchain") from error
    root = Path(result.stdout.strip()).resolve().parent.parent
    return [root / "bin/lean", root / "bin/lake", *sorted((root / "lib/lean").glob("*.so*"))]


def inputs(workspace: Path, package: Package) -> str:
    if any(os.environ.get(name) for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN",
                                           "LD_LIBRARY_PATH", "LD_PRELOAD")):
        raise OSError("native cache does not support external Lean search paths or toolchain overrides")
    manifest = json.loads((workspace / "lake-manifest.json").read_bytes())
    if manifest.get("packagesDir", ".lake/packages") != ".lake/packages" or any(
            value.get("type") == "path" for value in manifest.get("packages", [])):
        raise OSError("native cache does not support external path dependencies")
    paths = [*workspace.glob("*.lean"), *sources(workspace / "Dovetail"), *sources(workspace / ".lake/packages")]
    paths += toolchain(workspace)
    paths += [workspace / name for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                                          "scripts/resource_limited_run.py", ".lake/build/bin/dovetail-audit")]
    installed = Path(__file__).resolve().parents[1]
    paths += list(installed.rglob("*.py"))
    inventory = {str(path.absolute()): [str(path.resolve()), file_hash(path)] for path in sorted(set(paths))}
    return digest({"schema": "pxc-native-cache-v1", "workspace": str(workspace.resolve()),
                   "package": digest(package), "architecture": platform.machine(), "sources": inventory,
                   "environment": {key: os.environ.get(key) for key in ("LEAN_CC", "CC", "CFLAGS", "LDFLAGS")}})


def _private(path: Path) -> bool:
    info = path.lstat()
    return stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid() and info.st_nlink == 1 and not info.st_mode & 0o077


def _key(root: Path) -> bytes:
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    info = root.lstat()
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise ValueError("native cache must be a private directory owned by this user")
    path = root / "key"
    try:
        descriptor = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW, 0o600)
    except FileExistsError:
        pass
    else:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(secrets.token_bytes(32))
    if not _private(path) or path.stat().st_size != 32:
        raise ValueError("native cache key must be a private regular file")
    return path.read_bytes()


def load(directory: Path, package: Package, key: str) -> ExecutableBuild | None:
    root = directory.parent / ".verification-cache"
    path = root / (digest(package) + ".json")
    try:
        if not _private(path) or path.stat().st_size > 1_048_576:
            return None
        record = json.loads(path.read_bytes())
        payload = record["payload"]
        expected = hmac.new(_key(root), digest(payload).encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(expected, record["mac"]) or payload["inputs"] != key:
            return None
        build = ExecutableBuild.model_validate(payload["build"])
        binary = native.executable(directory)
        if (not build.ok or build.package_sha256 != digest(package) or build.entrypoint != package.entrypoint
                or build.path != str(binary) or binary.is_symlink() or not binary.is_file()
                or build.sha256 != file_hash(binary) or build.architecture != platform.machine()
                or native.elf_architecture(binary) != build.architecture or native.audit_problems(build.audit)):
            return None
        return build.model_copy(update={"reused": True, "inputs_sha256": key})
    except (OSError, ValueError, KeyError, TypeError):
        return None


def save(directory: Path, package: Package, key: str, build: ExecutableBuild) -> None:
    root = directory.parent / ".verification-cache"
    secret = _key(root)
    payload = {"inputs": key, "build": build.model_dump(mode="json")}
    record = {"payload": payload, "mac": hmac.new(secret, digest(payload).encode(), hashlib.sha256).hexdigest()}
    path = root / (digest(package) + ".json")
    temporary = path.with_suffix("." + secrets.token_hex(8) + ".tmp")
    descriptor = os.open(temporary, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(descriptor, "w") as handle:
            json.dump(record, handle, sort_keys=True)
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)
