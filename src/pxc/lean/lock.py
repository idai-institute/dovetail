"""Workspace-wide serialization: one Lean job (and no source writes during it) at a time."""
from __future__ import annotations

import fcntl
import os
import threading
from contextlib import contextmanager
from pathlib import Path
from typing import Iterator

LOCK_NAME = ".pxc-lean.lock"

_registry_guard = threading.Lock()
_thread_locks: dict[str, threading.RLock] = {}
_depth: dict[str, tuple[int, int]] = {}  # path -> (fd, depth); only touched by the RLock owner


def _rlock(path: str) -> threading.RLock:
    with _registry_guard:
        return _thread_locks.setdefault(path, threading.RLock())


@contextmanager
def workspace_lock(workspace: Path) -> Iterator[None]:
    """Exclusive fcntl lock on `<workspace>/.pxc-lean.lock`.

    Re-entrant for the owning thread; other threads of this process wait on an RLock first,
    other processes wait on the flock (it blocks until the running Lean job finishes).
    """
    path = str(Path(workspace).resolve() / LOCK_NAME)
    local = _rlock(path)
    with local:
        if path in _depth:
            fd, depth = _depth[path]
            _depth[path] = (fd, depth + 1)
        else:
            Path(path).parent.mkdir(parents=True, exist_ok=True)
            fd = os.open(path, os.O_RDWR | os.O_CREAT, 0o644)
            try:
                fcntl.flock(fd, fcntl.LOCK_EX)
            except BaseException:
                os.close(fd)
                raise
            _depth[path] = (fd, 1)
        try:
            yield
        finally:
            fd, depth = _depth[path]
            if depth > 1:
                _depth[path] = (fd, depth - 1)
            else:
                del _depth[path]
                fcntl.flock(fd, fcntl.LOCK_UN)
                os.close(fd)
