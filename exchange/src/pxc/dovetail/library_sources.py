"""Portable library locks and immutable source snapshots, separate from build caches."""
from __future__ import annotations

import fcntl
import gzip
import hashlib
import io
import os
import re
import shutil
import tarfile
import tempfile
from contextlib import contextmanager
from pathlib import Path
from .encoding import canonical, decode, digest
from .errors import require
from .models import LibraryLock, SourceFile
from .store import atomic_write, file_digest

MAX_ARCHIVE = 64 * 1024 * 1024
MAX_SOURCES = 128 * 1024 * 1024
MAX_TAR_BYTES = MAX_SOURCES + 20000 * 1024 + 1048576
ROOT_FILES = {"Dovetail.lean", "DovetailNodeCore.lean", "DovetailAudit.lean", "Verification.lean", "lakefile.lean",
              "lake-manifest.json", "lean-toolchain", "LICENSE", "LICENSE-MIT", "LICENSE-APACHE"}
SOURCE_DIRS = ("Dovetail", "library/entries", "protocols", "scripts", "exchange/src/pxc", "ethereum", "LICENSES")


def included(name: str) -> bool:
    parts = Path(name).parts
    if any(part.startswith(".") or part == "__pycache__" for part in parts):
        return False
    return (name in ROOT_FILES or (name.startswith("Dovetail/") and name.endswith(".lean"))
            or (name.startswith("LICENSES/") and name.endswith((".txt", ".md")))
            or (name.startswith(("library/entries/", "protocols/")) and name.endswith(".json"))
            or (name.startswith("scripts/") and name.endswith((".py", ".sh")))
            or (name.startswith("exchange/src/pxc/") and name.endswith((".py", ".sol", ".json")))
            or name in {"exchange/uv.lock", "exchange/pyproject.toml"}
            or (name.startswith("ethereum/") and (name.endswith((".lean", ".py", ".json", ".sol", ".hex"))
                or Path(name).name in {"lean-toolchain", "lake-manifest.json", "lakefile.toml"})))


def inventory(root: Path) -> dict[str, dict]:
    result = {}
    total = 0
    for directory, children, files in os.walk(root, followlinks=False):
        prefix = Path(directory).relative_to(root)
        children[:] = [name for name in children if not name.startswith(".") and name != "__pycache__"
                      and any(str(prefix / name) == part or part.startswith(str(prefix / name) + "/")
                              or str(prefix / name).startswith(part + "/") for part in SOURCE_DIRS)]
        for name in children:
            require(not (Path(directory) / name).is_symlink(), "library_source_unsafe", "Library source directories cannot be symbolic links.")
        for name in files:
            path = Path(directory) / name
            relative = path.relative_to(root).as_posix()
            if not included(relative):
                continue
            SourceFile(path=relative, sha256="0" * 64)
            total += path.lstat().st_size
            require(total <= MAX_SOURCES and len(result) < 20000, "library_source_limit", "Library source snapshot exceeds its size or file-count budget.")
            result[relative] = {"sha256": file_digest(path), "executable": bool(path.stat().st_mode & 0o111)}
    require({"lean-toolchain", "lakefile.lean", "lake-manifest.json", "Dovetail.lean"} <= result.keys(),
            "library_source_missing", "The source must contain a complete Dovetail library and pinned Lake dependencies.")
    for name in ("lake-manifest.json", "ethereum/lake-manifest.json"):
        if name not in result:
            continue
        manifest = decode((root / name).read_bytes())
        require(manifest.get("packagesDir", ".lake/packages") == ".lake/packages"
                and all(value.get("type") == "git" and re.fullmatch(r"[0-9a-f]{40}", value.get("rev", ""))
                        for value in manifest.get("packages", [])),
                "library_dependency_unpinned", "Portable libraries require commit-pinned Git dependencies and private Lake paths.")
    return dict(sorted(result.items()))


def pack(root: Path) -> tuple[bytes, dict]:
    files = inventory(root)
    buffer = io.BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", mtime=0) as compressed, tarfile.open(fileobj=compressed, mode="w|") as archive:
        for name, info in files.items():
            data = (root / name).read_bytes()
            require(hashlib.sha256(data).hexdigest() == info["sha256"], "library_source_changed", "Source changed while taking its snapshot.")
            member = tarfile.TarInfo(name)
            member.size = len(data)
            member.mode = 0o755 if info["executable"] else 0o644
            archive.addfile(member, io.BytesIO(data))
    require(inventory(root) == files, "library_source_changed", "Source inventory changed while taking its snapshot.")
    data = buffer.getvalue()
    require(len(data) <= MAX_ARCHIVE, "library_source_limit", "Compressed library exceeds its download budget.")
    return data, files


@contextmanager
def locked(root: Path):
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    require(not root.is_symlink() and root.stat().st_uid == os.getuid() and not root.stat().st_mode & 0o077,
            "library_cache_unsafe", "Library storage must be a private directory owned by this user.")
    with os.fdopen(os.open(root / "lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600), "a+") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def unpack(root: Path, data: bytes, expected: str) -> Path:
    identity = hashlib.sha256(data).hexdigest()
    target = root / "sources" / identity
    if target.exists():
        require(not target.is_symlink() and digest(inventory(target)) == expected,
                "library_source_changed", "An installed library snapshot was modified; it cannot supply verification evidence.")
        return target
    target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".install-", dir=target.parent) as temporary:
        staging = Path(temporary) / "source"
        staging.mkdir(mode=0o700)
        total, names = 0, set()
        try:
            with gzip.GzipFile(fileobj=io.BytesIO(data), mode="rb") as compressed:
                expanded = compressed.read(MAX_TAR_BYTES + 1)
            require(len(expanded) <= MAX_TAR_BYTES, "library_source_limit", "Expanded archive headers and sources exceed their budget.")
            with tarfile.open(fileobj=io.BytesIO(expanded), mode="r:") as archive:
                for member in archive:
                    SourceFile(path=member.name, sha256="0" * 64)
                    require(member.isfile() and included(member.name) and member.name not in names,
                            "library_archive_unsafe", "A library archive contains an unexpected, duplicate or non-regular source file.")
                    names.add(member.name)
                    total += member.size
                    require(total <= MAX_SOURCES and len(names) <= 20000, "library_source_limit", "Expanded library exceeds its budget.")
                    path = staging / member.name
                    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                    with archive.extractfile(member) as reader, path.open("xb") as writer:
                        shutil.copyfileobj(reader, writer)
                    path.chmod(0o500 if member.mode & 0o111 else 0o400)
        except (tarfile.TarError, EOFError) as error:
            raise ValueError("Invalid library archive") from error
        require(digest(inventory(staging)) == expected, "library_source_changed", "Downloaded sources differ from the signed source inventory.")
        staging.rename(target)
    return target


def save_install(root: Path, lock: LibraryLock, data: bytes) -> Path:
    from pxc.library.store import LibraryStore

    require(hashlib.sha256(data).hexdigest() == lock.bundle_digest, "library_archive_changed", "Library archive differs from the selected release.")
    with locked(root):
        target = unpack(root, data, lock.source_digest)
        entry = LibraryStore(target).get(lock.entry)
        require(entry is not None and digest(entry.model_dump(mode="json")) == lock.entry_digest
                and (target / "lean-toolchain").read_text().strip() == lock.lean_toolchain,
                "library_catalog_mismatch", "Installed source does not match the selected catalog entry or toolchain.")
        atomic_write(root / "archives" / (lock.bundle_digest + ".tar.gz"), data)
        atomic_write(root / "installed" / (digest(lock) + ".json"), canonical(lock))
    return target


def resolve(root: Path, lock: LibraryLock) -> Path:
    record = root / "installed" / (digest(lock) + ".json")
    require(record.is_file() and not record.is_symlink() and record.stat().st_size <= 65536,
            "library_not_installed", "Install this project's exact library release on this node before verification.",
            reference=f"{lock.source}/{lock.entry}", version=lock.version, lock=lock.model_dump(mode="json"))
    require(digest(decode(record.read_bytes())) == digest(lock), "library_lock_changed", "Installed library record does not match the project lock.")
    target = root / "sources" / lock.bundle_digest
    require(not target.is_symlink() and target.is_dir() and digest(inventory(target)) == lock.source_digest,
            "library_source_changed", "The project's installed library sources changed; restore the pinned release before continuing.")
    return target
