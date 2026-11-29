"""The library's git side: a worktree of the Dovetail submodule on the local branch `library/proposals`.

    git -C dovetail worktree add work/library-dovetail -b library/proposals <pinned sha>

The submodule's own checkout is never touched, and nothing is ever pushed. Commits use the
user's own git identity (no author override, no attribution lines). One fcntl lock next to the
worktree serialises every write-and-commit across threads and processes.
"""
from __future__ import annotations

import fcntl
import os
import subprocess
import threading
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path

from pxc.core.config import PROJECT_ROOT, dovetail_source, library_commit

BRANCH = "library/proposals"
_thread_lock = threading.RLock()


def default_worktree() -> Path:
    return Path(os.environ.get("PXC_LIBRARY_WORKTREE", PROJECT_ROOT / "work" / "library-dovetail"))


class GitError(RuntimeError):
    pass


def git(cwd: Path, *args: str, check: bool = True) -> str:
    done = subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True,
                          env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})
    if check and done.returncode != 0:
        raise GitError(f"git {' '.join(args)} failed in {cwd}:\n{done.stderr.strip() or done.stdout.strip()}")
    return done.stdout.strip()


class LibraryRepo:
    def __init__(self, worktree: Path | None = None, source: Path | None = None, branch: str = BRANCH):
        self.worktree = Path(worktree or default_worktree()).resolve()
        self.source = Path(source or dovetail_source()).resolve()
        self.branch = branch
        self.lock_path = self.worktree.with_name(self.worktree.name + ".lock")

    def exists(self) -> bool:
        return (self.worktree / ".git").exists()

    def pinned_sha(self) -> str:
        try:
            return library_commit(self.source)
        except RuntimeError as error:
            raise GitError(str(error)) from error

    def ensure(self) -> Path:
        """Create the worktree (idempotent). Re-uses the branch if it already exists."""
        if self.exists():
            current = git(self.worktree, "rev-parse", "--abbrev-ref", "HEAD")
            if current != self.branch:
                raise GitError(f"{self.worktree} is on {current!r}, expected {self.branch!r}")
            return self.worktree
        self.worktree.parent.mkdir(parents=True, exist_ok=True)
        git(self.source, "worktree", "prune")
        has_branch = git(self.source, "branch", "--list", self.branch) != ""
        if has_branch:
            git(self.source, "worktree", "add", str(self.worktree), self.branch)
        else:
            git(self.source, "worktree", "add", str(self.worktree), "-b", self.branch, self.pinned_sha())
        return self.worktree

    def head(self) -> str:
        return git(self.worktree, "rev-parse", "HEAD")

    def base_commit(self) -> str:
        """The Dovetail commit the branch started from (merge base with the pinned library commit)."""
        return git(self.worktree, "merge-base", "HEAD", self.pinned_sha(), check=False) or self.head()

    @contextmanager
    def locked(self) -> Iterator[None]:
        with _thread_lock:
            self.lock_path.parent.mkdir(parents=True, exist_ok=True)
            fd = os.open(self.lock_path, os.O_RDWR | os.O_CREAT, 0o644)
            try:
                fcntl.flock(fd, fcntl.LOCK_EX)
                yield
            finally:
                fcntl.flock(fd, fcntl.LOCK_UN)
                os.close(fd)

    def commit(self, paths: list[str], message: str) -> str | None:
        """Stage `paths` (relative to the worktree) and commit them. Returns the new sha, or None
        when nothing changed. Call inside `locked()` together with the writes."""
        if not paths:
            return None
        git(self.worktree, "add", "--", *paths)
        staged = subprocess.run(["git", "-C", str(self.worktree), "diff", "--cached", "--quiet"])
        if staged.returncode == 0:
            return None
        git(self.worktree, "commit", "-q", "-m", message)
        return self.head()

    def log(self, n: int = 5) -> list[str]:
        return git(self.worktree, "log", "--oneline", f"-{n}").splitlines()
