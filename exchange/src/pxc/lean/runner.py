"""Run Lean/Lake commands through Dovetail's resource limiter, one at a time.

Every command is wrapped as `python3 scripts/resource_limited_run.py -- ...` inside the
workspace (by default 2 GiB, no swap, 200 % CPU, LEAN_NUM_THREADS=1, see dovetail/AGENTS.md).
Commands start in their own session so a timeout kills the whole process group (limiter,
systemd-run, lake, lean).

The limits are configurable for hosts that can give Lean more, never bypassed: the limiter
creates a scope or reuses a compatible enclosing Dovetail scope, and fails closed
when the requested limits cannot be enforced. Each variable takes a
positive integer or `all` (the whole machine); unset keeps Dovetail's default.

    PXC_LEAN_MEMORY_MIB    scope memory limit in MiB          (all = physical RAM)
    PXC_LEAN_CPU_PERCENT   scope CPU quota, 100 per core       (all = 100 x cores)
    PXC_LEAN_THREADS       LEAN_NUM_THREADS inside the scope   (all = number of cores)
"""
from __future__ import annotations

import os
import shutil
import signal
import subprocess
import sys
import time
from collections.abc import Callable, Mapping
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


class LimitError(ValueError):
    pass


@dataclass(frozen=True)
class LeanLimits:
    """Overrides of the limiter's defaults; None keeps Dovetail's own value."""
    memory_mib: int | None = None
    cpu_percent: int | None = None
    threads: int | None = None

    @classmethod
    def from_env(cls, env: dict[str, str] | None = None) -> LeanLimits:
        env = os.environ if env is None else env
        cores = os.cpu_count() or 1
        return cls(memory_mib=_limit(env, "PXC_LEAN_MEMORY_MIB", _physical_mib),
                   cpu_percent=_limit(env, "PXC_LEAN_CPU_PERCENT", lambda: 100 * cores),
                   threads=_limit(env, "PXC_LEAN_THREADS", lambda: cores))

    def limiter_args(self) -> list[str]:
        args: list[str] = []
        if self.memory_mib is not None:
            args += ["--memory-mib", str(self.memory_mib)]
        if self.cpu_percent is not None:
            args += ["--cpu-percent", str(self.cpu_percent)]
        return args

    def command_prefix(self) -> list[str]:
        """The limiter forces LEAN_NUM_THREADS=1; `env` inside the scope sets the chosen value."""
        return [] if self.threads is None else ["env", f"LEAN_NUM_THREADS={self.threads}"]


def _physical_mib() -> int:
    return os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") // (1024 * 1024)


def _limit(env: Mapping[str, str], name: str, everything: Callable[[], int]) -> int | None:
    raw = env.get(name, "").strip()
    if not raw:
        return None
    if raw.lower() == "all":
        return everything()
    if not raw.isdigit() or int(raw) <= 0:
        raise LimitError(f"{name} must be a positive integer or 'all', not {raw!r}")
    return int(raw)


def limited(command: list[str], limits: LeanLimits | None = None, limiter: str | Path = LIMITER) -> list[str]:
    """The argv that runs `command` under the limiter (by default relative to the workspace root;
    pass the absolute `limiter` path to run from another directory)."""
    limits = LeanLimits.from_env() if limits is None else limits
    return [sys.executable, str(limiter), *limits.limiter_args(), "--", *limits.command_prefix(), *command]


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
