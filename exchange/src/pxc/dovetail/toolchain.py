"""Pinned, checksum-verified external tools in an operator-owned cache."""
from __future__ import annotations

import io
import os
import platform
import tarfile
import urllib.request
import zipfile
from pathlib import Path
from typing import Literal

from .encoding import blob_digest, canonical, decode
from .errors import DovetailError, require
from .models import Contract
from .store import atomic_write

VERSIONS = {"solc": "0.8.39", "anvil": "1.10.1", "z3": "5.3.3"}
PINS = {
    "aarch64": {
        "solc": ("https://github.com/argotorg/solidity/releases/download/v0.8.39/solc-static-linux-arm",
                 "9dbfa9fe45407d5a0c73a844b0afbc69d5c70ff42867f0334b024218580200e6", "binary"),
        "anvil": ("https://github.com/foundry-rs/foundry/releases/download/v1.10.1/foundry_v1.10.1_linux_arm64.tar.gz",
                  "a040ac0f6ec0953ede57a7a130d46b43f185a5167feb69856e37ef03710b230d", "tar"),
        "z3": ("https://github.com/Z3Prover/z3/releases/download/z3-5.3.3/z3-5.3.3-arm64-glibc-2.38.zip",
               "d4586e12af2609499e07d615ac578256125b19f396f0d6ca358fe7b22988bcec", "zip"),
    },
    "x86_64": {
        "solc": ("https://github.com/argotorg/solidity/releases/download/v0.8.39/solc-static-linux",
                 "b8b0642d46838575d3177628b685564b52f51f2aee546cb4dce781951d23c666", "binary"),
        "anvil": ("https://github.com/foundry-rs/foundry/releases/download/v1.10.1/foundry_v1.10.1_linux_amd64.tar.gz",
                  "577ba5548f74748c7e75bd324a98084b8812b1a34001b5c9527c832975ad06bc", "tar"),
        "z3": ("https://github.com/Z3Prover/z3/releases/download/z3-5.3.3/z3-5.3.3-x64-glibc-2.39.zip",
               "d56f60b06f432f33de5810f7f1a384a339131f361e2d54d08ea83eea14326880", "zip"),
    },
}


def root() -> Path:
    path = Path(os.environ.get("DOVETAIL_TOOLCHAIN_DIR", Path.home() / ".cache/dovetail/toolchains"))
    require(not path.is_symlink(), "toolchain_unsafe", "Toolchain cache cannot be a symbolic link.")
    path.mkdir(parents=True, exist_ok=True, mode=0o700)
    require(path.stat().st_uid == os.getuid() and path.stat().st_mode & 0o022 == 0,
            "toolchain_unsafe", "Toolchain cache must be owned by this user and not writable by others.")
    return path


def pin(name: str) -> tuple[str, str, str]:
    require(platform.system() == "Linux" and platform.machine() in PINS, "platform_unsupported",
            "Managed verification tools currently support Linux aarch64 and x86_64.")
    return PINS[platform.machine()][name]


def resolve(name: str) -> Path:
    _url, expected, _format = pin(name)
    directory = root() / f"{name}-{VERSIONS[name]}-{platform.machine()}"
    manifest = directory / "manifest.json"
    require(manifest.is_file() and not manifest.is_symlink(), "toolchain_missing",
            "Install the pinned verification tool through toolchain.install.", tool=name)
    record = decode(manifest.read_bytes())
    executable = directory / name
    require(record.get("archive_digest") == expected and executable.is_file() and not executable.is_symlink()
            and blob_digest(executable.read_bytes()) == record.get("executable_digest"),
            "toolchain_corrupt", "Pinned tool bytes no longer match the verified installation.", tool=name)
    return executable


def install_tool(name: str) -> dict:
    url, expected, format_name = pin(name)
    directory = root() / f"{name}-{VERSIONS[name]}-{platform.machine()}"
    require(not directory.is_symlink(), "toolchain_unsafe", "Tool directory cannot be a symbolic link.")
    if (directory / "manifest.json").exists():
        return {"tool": name, "version": VERSIONS[name], "path": str(resolve(name)), "cached": True}
    archive = bytearray()
    with urllib.request.urlopen(url, timeout=30) as response:
        while chunk := response.read(1024 * 1024):
            archive.extend(chunk)
            require(len(archive) <= 256 * 1024 * 1024, "download_limit", "Tool download exceeds 256 MiB.")
    require(blob_digest(bytes(archive)) == expected, "download_digest_mismatch", "Tool download does not match the pinned release checksum.")
    if format_name == "tar":
        with tarfile.open(fileobj=io.BytesIO(archive)) as handle:
            member = handle.getmember(name)
            require(member.isfile() and member.size <= 256 * 1024 * 1024, "archive_invalid", "Tool archive does not contain a bounded regular executable.")
            executable = handle.extractfile(member).read()
    elif format_name == "zip":
        with zipfile.ZipFile(io.BytesIO(archive)) as handle:
            matches = [member for member in handle.infolist() if member.filename.endswith("/bin/" + name)]
            require(len(matches) == 1 and matches[0].file_size <= 256 * 1024 * 1024,
                    "archive_invalid", "Tool archive does not contain one bounded executable.")
            executable = handle.read(matches[0])
    else:
        executable = bytes(archive)
    directory.mkdir(mode=0o700, exist_ok=True)
    atomic_write(directory / name, executable, 0o500)
    record = {"tool": name, "version": VERSIONS[name], "url": url, "archive_digest": expected,
              "executable_digest": blob_digest(executable), "architecture": platform.machine()}
    atomic_write(directory / "manifest.json", canonical(record), 0o400)
    return {**record, "path": str(resolve(name)), "cached": False}


class ToolArgs(Contract):
    tool: Literal["solc", "anvil", "z3"]


class Empty(Contract):
    pass


def install(service) -> None:
    def download(args: ToolArgs):
        require(service.local_control, "local_control_required", "Install tools through the local Dovetail CLI or MCP session.")
        return install_tool(args.tool)

    def show(_args):
        tools = []
        for name, version in VERSIONS.items():
            try:
                tools.append({"tool": name, "version": version, "path": str(resolve(name)), "status": "installed"})
            except DovetailError as error:
                tools.append({"tool": name, "version": version, "status": "unavailable", "error": error.payload()})
        return {"tools": tools}

    service.register("toolchain.install", ToolArgs, download, "Install a pinned tool from its official release and verify its checksum.")
    service.register("toolchain.show", Empty, show, "Inspect exact installed verifier and EVM tool identities.", True)
