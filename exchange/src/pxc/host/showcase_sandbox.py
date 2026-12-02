"""Filesystem isolation for ordinary interactive Codex participants on Linux."""
from __future__ import annotations

import os
import shutil
from pathlib import Path

from pxc.dovetail.errors import require

TOKEN_ENV = "DOVETAIL_GATEWAY_TOKEN"


def command(binary: Path, workspace: Path, profile: Path, arguments: list[str]) -> list[str]:
    """Expose OS tools, one workspace and one login; never the host home or demo state."""
    bwrap = shutil.which("bwrap")
    require(bwrap is not None, "terminal_sandbox_missing", "Install Bubblewrap before launching the Linux terminal demo.")
    argv = [bwrap, "--die-with-parent", "--unshare-user", "--unshare-pid", "--unshare-ipc", "--unshare-uts"]
    for path in ("/usr", "/bin", "/sbin", "/lib", "/lib64"):
        if Path(path).exists():
            argv += ["--ro-bind", path, path]
    argv += ["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--dir", "/etc"]
    for path in ("/etc/ssl", "/etc/resolv.conf", "/etc/hosts", "/etc/nsswitch.conf", "/etc/passwd", "/etc/group",
                 "/etc/ld.so.cache", "/etc/localtime"):
        if Path(path).exists():
            argv += ["--ro-bind", str(Path(path).resolve()), path]
    for name in ("codex-code-mode-host", "codex-exec-server"):
        helper = binary.with_name(name)
        if helper.is_file():
            argv += ["--ro-bind", str(helper), "/" + name]
    argv += ["--dir", str(Path.home()), "--bind", str(profile), str(Path.home() / ".codex"),
             "--bind", str(workspace), "/workspace", "--ro-bind", str(binary), "/codex",
             "--chdir", "/workspace", "--", "/codex", *arguments]
    return argv


def environment(token: str) -> dict[str, str]:
    """Drop host credentials and control variables; keep only terminal basics and the scoped gateway token."""
    allowed = ("HOME", "USER", "LOGNAME", "TERM", "COLORTERM", "LANG", "LC_ALL", "TZ")
    return {**{key: os.environ[key] for key in allowed if key in os.environ},
            "PATH": "/usr/local/bin:/usr/bin:/bin", TOKEN_ENV: token}
