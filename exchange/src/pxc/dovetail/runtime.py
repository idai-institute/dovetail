"""Execute a hash-bound native protocol core with bounded input, output and time."""
from __future__ import annotations

import os
import sys
from pathlib import Path
from typing import Any

from .encoding import canonical, decode
from .errors import DovetailError, require
from .process import run
from .store import file_digest


class NativeCore:
    def __init__(self, executable: Path, expected_digest: str):
        self.executable = executable
        self.expected_digest = expected_digest

    def __call__(self, operation: str, **arguments: Any) -> Any:
        require(not self.executable.is_symlink(), "runtime_corrupt", "Runtime cannot be a symbolic link.")
        require(file_digest(self.executable) == self.expected_digest, "runtime_corrupt",
                "Installed executable differs from the independently checked release.")
        data = canonical({"operation": operation, **arguments}) + b"\n"
        require(len(data) <= 1_048_576, "input_limit", "Native core input exceeds 1 MiB.")

        from pxc.core.config import dovetail_source

        limiter = dovetail_source() / "scripts/resource_limited_run.py"
        command = [sys.executable, str(limiter), "--", "/usr/bin/prlimit", "--cpu=5:5",
                   "--fsize=1048576:1048576", "--core=0:0", "--", str(self.executable)]
        environment = {"PATH": "/usr/bin:/bin", "LEAN_NUM_THREADS": "1", "LC_ALL": "C",
                       "XDG_RUNTIME_DIR": f"/run/user/{os.getuid()}",
                       "DBUS_SESSION_BUS_ADDRESS": f"unix:path=/run/user/{os.getuid()}/bus"}
        try:
            result = run(command, input_data=data, timeout=10, environment=environment)
        except OSError as error:
            raise DovetailError("runtime_failed", "The native core could not complete within its limits.") from error
        require(result["returncode"] == 0, "runtime_failed", "The native core rejected this operation.")
        response = decode(result["stdout"])
        require(isinstance(response, dict) and response.get("ok") is True,
                "runtime_failed", "Native core returned an invalid response.")
        return response["result"]


def installed_core(store, release: dict[str, Any]) -> NativeCore:
    identity = release["runtime_digest"]
    root = store.home / "runtimes"
    require(not root.is_symlink(), "runtime_corrupt", "Runtime directory cannot be a symbolic link.")
    root.mkdir(mode=0o700, exist_ok=True)
    executable = root / identity
    if not executable.exists() and not executable.is_symlink():
        store.copy_artifact(identity, executable, 0o500)
    require(executable.stat().st_uid == os.getuid(), "runtime_corrupt", "Runtime has an unexpected owner.")
    return NativeCore(executable, identity)
