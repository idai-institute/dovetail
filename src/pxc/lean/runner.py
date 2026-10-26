"""Run Lean/Lake commands through Dovetail's resource limiter, one at a time.

Every command is wrapped as `python3 scripts/resource_limited_run.py -- ...` inside the
workspace (2 GiB, no swap, LEAN_NUM_THREADS=1, see dovetail/AGENTS.md). Commands start in their
own session so a timeout kills the whole process group (limiter, systemd-run, lake, lean).
"""
from __future__ import annotations

import os
import shutil
import signal
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

LIMITER = "scripts/resource_limited_run.py"


@dataclass
class Completed:
    argv: list[str]
    returncode: int | None
    stdout: str
    stderr: str
    duration_s: float
    timed_out: bool = False
    log_path: str | None = None
    extra: dict = field(default_factory=dict)

    @property
    def ok(self) -> bool:
        return self.returncode == 0 and not self.timed_out

    @property
    def output(self) -> str:
        return self.stdout + ("\n" if self.stdout and self.stderr else "") + self.stderr


def limited(command: list[str]) -> list[str]:
    """The argv that runs `command` under the limiter (relative to the workspace root)."""
    return [sys.executable, LIMITER, "--", *command]


def lean_env(extra: dict | None = None) -> dict[str, str]:
    env = os.environ.copy()
    if shutil.which("lake", path=env.get("PATH")) is None:
        elan = Path.home() / ".elan" / "bin"
        env["PATH"] = f"{elan}{os.pathsep}{env.get('PATH', '')}"
    for key, value in (extra or {}).items():
        env[str(key)] = str(value)
    return env


def run(argv: list[str], cwd: Path, timeout_s: float, stdin: str | None = None,
        env: dict | None = None, log_path: Path | None = None) -> Completed:
    """Run argv (already wrapped by `limited` when it touches Lean) with a process-group timeout."""
    start = time.monotonic()
    process = subprocess.Popen(argv, cwd=cwd, env=lean_env(env), text=True,
                               stdin=subprocess.PIPE if stdin is not None else subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               start_new_session=True)
    timed_out = False
    try:
        stdout, stderr = process.communicate(input=stdin, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        timed_out = True
        _kill_group(process, signal.SIGTERM)
        try:
            stdout, stderr = process.communicate(timeout=15)
        except subprocess.TimeoutExpired:
            _kill_group(process, signal.SIGKILL)
            stdout, stderr = process.communicate()
    except BaseException:
        _kill_group(process, signal.SIGKILL)
        process.communicate()
        raise
    done = Completed(argv=list(argv), returncode=None if timed_out else process.returncode,
                     stdout=stdout or "", stderr=stderr or "",
                     duration_s=round(time.monotonic() - start, 3), timed_out=timed_out)
    if timed_out:
        done.stderr += f"\n[pxc] timed out after {timeout_s}s; process group killed\n"
    if log_path is not None:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(
            f"$ {' '.join(argv)}\n# cwd={cwd}\n# exit={done.returncode} timed_out={timed_out} "
            f"duration_s={done.duration_s}\n--- stdout ---\n{done.stdout}\n--- stderr ---\n{done.stderr}\n")
        done.log_path = str(log_path)
    return done


def _kill_group(process: subprocess.Popen, sig: int) -> None:
    try:
        os.killpg(process.pid, sig)
    except (ProcessLookupError, PermissionError):
        pass
