#!/usr/bin/env python3
"""Run the current Lake project's Lean frontend without retaining Lake in memory.

This preserves Lake's complete environment and the selected toolchain. It does
not impose resource limits: local proof checks still need resource_limited_run.py.
"""
import json
import os
import shutil
import subprocess
import sys


def lake_environment(cwd=None) -> dict[str, str]:
    """Resolve the selected Lake project environment, then release the Lake process."""
    result = subprocess.run(
        ["lake", "env", sys.executable, "-c",
         "import json, os; print(json.dumps(dict(os.environ)))"],
        stdout=subprocess.PIPE, check=True, text=True, cwd=cwd,
    )
    environment = json.loads(result.stdout)
    if not isinstance(environment, dict) or not all(
        isinstance(key, str) and isinstance(value, str) for key, value in environment.items()
    ):
        raise ValueError("Lake returned an invalid process environment")
    return environment


def main() -> None:
    environment = lake_environment()
    executable = shutil.which("lean", path=environment.get("PATH", ""))
    if executable is None:
        raise FileNotFoundError("Lake's environment does not provide Lean")
    os.execve(executable, [executable, "-j1", *sys.argv[1:]], environment)


if __name__ == "__main__":
    main()
