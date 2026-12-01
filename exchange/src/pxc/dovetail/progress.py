"""Bounded worker progress for presentation; only completed receipts establish verification."""
from __future__ import annotations

import re
import time
from pathlib import Path

from .encoding import canonical, decode
from .errors import DovetailError
from .store import atomic_write


def write(workspace: Path, stage: str, **details) -> None:
    workspace.mkdir(mode=0o700, parents=True, exist_ok=True)
    atomic_write(workspace / "progress.json", canonical({"stage": stage, "updated_at": time.time(),
                                                       "informational_only": True, **details}))


def read(workspace: Path) -> dict | None:
    path = workspace / "progress.json"
    try:
        if path.is_symlink() or not path.is_file() or path.stat().st_size > 16384:
            return None
        value = decode(path.read_bytes())
    except (OSError, DovetailError):
        return None
    return value if isinstance(value, dict) and value.get("informational_only") is True else None


class ReplayProgress:
    def __init__(self, workspace: Path):
        self.workspace = workspace
        self.pending = b""
        self.completed = 0
        self.total = None

    def __call__(self, stream: str, chunk: bytes) -> None:
        if stream != "stderr":
            return
        lines = (self.pending + chunk).split(b"\n")
        self.pending = lines.pop()[-4096:]
        for line in lines:
            match = re.fullmatch(rb"Replayed ([0-9]{1,5})/([0-9]{1,5}): ([A-Za-z0-9_.]{1,256})", line)
            if match is None:
                continue
            completed, total = int(match[1]), int(match[2])
            if not self.completed < completed <= total <= 20000 or self.total not in {None, total}:
                continue
            self.completed, self.total = completed, total
            write(self.workspace, "evm-replay", completed_modules=completed, total_modules=total,
                  module=match[3].decode("ascii"))
