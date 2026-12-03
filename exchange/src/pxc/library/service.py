"""The library service: one object behind the CLI, the MCP server and the REST API.

`Library` reads entries from the store in the `library/proposals` worktree when it is initialised
(`pxc library init`), and otherwise falls back to the request templates in `library/catalog` (read
only: no submissions, reviews or checks). Writes (seed, check, review, accepted submissions) go
through `LibraryRepo.locked()` and end in one local commit each.

Hosting (the host mounts both under one app):

    lib = Library.open()                         # or Library(root=..., state_dir=...)
    mounts = [..., lib.mounted()]                # MCP at /library/mcp, bearer auth for library_submit
    app = build_app(mounts, background=[..., lib.background])
    mount_rest(app, lib)                         # REST at /library/api (inserted before /library)
"""
from __future__ import annotations

import asyncio
from collections.abc import Callable
from datetime import UTC
from pathlib import Path
from typing import Any

from pxc.core.auth import BearerAuthMiddleware, TokenStore
from pxc.core.clock import Clock, SystemClock
from pxc.core.config import PROJECT_ROOT, ServerConfig, dovetail_source

from .catalog import CatalogEntry, load_catalog
from .checker import Checker, LeanChecker
from .gitstore import LibraryRepo, default_worktree
from .render import DEFAULT_LIBRARY_ID
from .search import search
from .seed import seed_entries
from .store import VERDICTS, Entry, LibraryStore, Reviewer, contributed_module, from_catalog
from .submissions import Submission, SubmissionDB, SubmissionError, Worker, validate_submission

DEFAULT_STATE = PROJECT_ROOT / "state" / "library"
SEED_MESSAGE = "Seed the library from the ranked properties doc and request templates"


class LibraryError(ValueError):
    pass


class Library:
    def __init__(self, root: Path | None = None, *, catalog_dir: Path | None = None,
                 library_id: str = DEFAULT_LIBRARY_ID, state_dir: Path | None = None,
                 db_path: Path | None = None, repo: LibraryRepo | None = None,
                 checker: Checker | Callable[[], Checker] | None = None, clock: Clock | None = None,
                 dovetail_root: Path | None = None, open_agent: str | None = None):
        """`root`: the library worktree (None: catalog-only, read-only mode). `checker`: a Checker or
        a factory (the real `LeanChecker` is built lazily, on first use). `open_agent`: when set,
        submissions without a valid agent token are accepted under this agent id."""
        self.library_id = library_id
        self.open_agent = open_agent
        self.catalog_dir = Path(catalog_dir or ServerConfig().library_catalog)
        self.clock = clock or SystemClock()
        self.repo = repo or (LibraryRepo(root) if root is not None else None)
        self.root = Path(root).resolve() if root is not None else None
        self.store = LibraryStore(self.root) if self.root is not None else None
        self.dovetail_root = Path(dovetail_root or dovetail_source())
        self._readonly_store = LibraryStore(self.dovetail_root) if root is None and catalog_dir is None else None
        if self._readonly_store is not None and not self._readonly_store.initialized():
            self._readonly_store = None
        self._checker = checker
        self.state_dir = Path(state_dir or DEFAULT_STATE)
        self._db_path = db_path
        self._subs: SubmissionDB | None = None
        self._tokens: TokenStore | None = None
        self.worker = Worker(self.process_next)
        self._catalog_cache: dict[str, CatalogEntry] | None = None

    @classmethod
    def open(cls, root: Path | None = None, **kwargs: Any) -> Library:
        """The default library: the worktree at `work/library-dovetail` if it exists."""
        root = Path(root or default_worktree())
        return cls(root if (root / ".git").exists() else None, **kwargs)

    @property
    def writable(self) -> bool:
        return self.store is not None and self.store.initialized()

    def entries(self) -> dict[str, Entry]:
        if self.writable:
            assert self.store is not None
            return self.store.load()
        if self._readonly_store is not None:
            return self._readonly_store.load()
        return {e.id: e for e in (from_catalog(c) for c in self.catalog().values())}

    def catalog(self) -> dict[str, CatalogEntry]:
        """Request templates keyed by catalog entry id (`family/name`): from the store when
        initialised, otherwise from `library/catalog`. Same content either way, same digests."""
        if self.writable:
            assert self.store is not None
            return self.store.catalog()
        if self._readonly_store is not None:
            return self._readonly_store.catalog()
        if self._catalog_cache is None:
            self._catalog_cache = load_catalog(self.catalog_dir)
        return self._catalog_cache

    def get(self, entry_id: str) -> Entry | None:
        entries = self.entries()
        if entry_id in entries:
            return entries[entry_id]
        return next((e for e in entries.values()
                     if e.catalog_entry is not None and e.catalog_entry.entry_id == entry_id), None)

    def search(self, query: str = "", **filters: Any) -> list[dict[str, Any]]:
        return search(list(self.entries().values()), query, **filters)

    def doc(self) -> str:
        from .store import render_doc
        if self.writable:
            assert self.store is not None
            if self.store.doc_path.is_file():
                return self.store.doc_path.read_text()
        return render_doc(list(self.entries().values()))

    def info(self) -> dict[str, Any]:
        entries = list(self.entries().values())
        counts = {k: sum(e.kind == k for e in entries) for k in ("property", "proof", "primitive", "template")}
        catalog = self.catalog()
        return {"library_id": self.library_id, "entries": len(catalog), "entry_ids": sorted(catalog),
                "families": sorted({e.family for e in catalog.values()}),
                "library_entries": len(entries), "kinds": counts,
                "human_reviewed": sum(e.review.human_reviewed for e in entries),
                "machine_checked": sum(e.check.status == "machine-checked" for e in entries),
                "store": str(self.root) if self.writable else None,
                "branch": self.repo.branch if self.repo and self.writable else None,
                "open_submissions": self.writable and self.open_agent is not None,
                "note": "entries that are not human reviewed are machine-checked at most; see status_label"}

    @property
    def subs(self) -> SubmissionDB:
        if self._subs is None:
            self._subs = SubmissionDB(self._db_path or self.state_dir / "library.db", self.clock)
        return self._subs

    @property
    def tokens(self) -> TokenStore:
        if self._tokens is None:
            self._tokens = TokenStore(self.subs.db)
        return self._tokens

    def issue_agent_token(self, agent_id: str, token: str | None = None) -> str:
        return self.tokens.issue(agent_id, token)

    def issue_admin_token(self, name: str, token: str | None = None) -> str:
        return self.subs.issue_admin(name, token)

    def _require_writable(self) -> tuple[LibraryStore, LibraryRepo]:
        if not self.writable or self.repo is None or self.store is None:
            raise LibraryError("the library store is not initialised; run `pxc library init`")
        return self.store, self.repo

    def init(self, *, force: bool = False) -> dict[str, Any]:
        """Create the worktree, write the seed entries and the doc, commit (idempotent)."""
        if self.repo is None:
            self.repo = LibraryRepo()
            self.root = self.repo.worktree
            self.store = LibraryStore(self.root)
        repo, store = self.repo, self.store
        assert store is not None
        repo.ensure()
        with repo.locked():
            if store.initialized() and store.load() and not force:
                return {"created": False, "entries": len(store.load()), "head": repo.head()}
            entries = seed_entries(self.dovetail_root, self.catalog_dir)
            paths = [store.save(e) for e in entries]
            paths.append(store.write_doc())
            sha = repo.commit(paths, SEED_MESSAGE)
        return {"created": True, "entries": len(entries), "commit": sha, "head": repo.head()}

    def checker(self) -> Checker:
        if self._checker is None:
            self._checker = LeanChecker(clock=self.clock)
        elif isinstance(self._checker, type) or not hasattr(self._checker, "check"):
            self._checker = self._checker()
        return self._checker  # type: ignore[return-value]

    def _module_files(self, entry: Entry) -> dict[str, str]:
        """Contributed modules of an entry, read from the store tree (to place in the checking tree)."""
        store, _ = self._require_writable()
        files = {}
        for decl in entry.lean:
            if decl.module.startswith("Dovetail/Library/") and (store.root / decl.module).is_file():
                files[decl.module] = (store.root / decl.module).read_text()
        return files

    def check(self, ids: list[str], progress: Callable[[Entry], None] | None = None) -> dict[str, Any]:
        """Machine-check entries one at a time (Lean outside the repo lock), then commit once."""
        store, repo = self._require_writable()
        entries = store.load()
        unknown = [i for i in ids if i not in entries]
        if unknown:
            raise LibraryError(f"unknown entries: {unknown}")
        results = {}
        for entry_id in ids:
            entry = entries[entry_id]
            record = self.checker().check(entry, self._module_files(entry))
            results[entry_id] = record
            if progress:
                progress(entry.model_copy(update={"check": record}))
        with repo.locked():
            current = store.load()
            paths = []
            for entry_id, record in results.items():
                paths.append(store.save(current[entry_id].model_copy(update={"check": record})))
            paths.append(store.write_doc())
            passed = sum(r.status == "machine-checked" for r in results.values())
            subject = (f"Machine-check {ids[0]}" if len(ids) == 1
                       else f"Machine-check {len(ids)} library entries")
            sha = repo.commit(paths, f"{subject} ({passed}/{len(ids)} passed)")
        return {"commit": sha, "results": {i: r.model_dump(mode="json") for i, r in results.items()}}

    def review(self, entry_id: str, by: str, note: str = "", unreview: bool = False,
               verdict: str | None = None) -> dict[str, Any]:
        """Record (or withdraw) a human review. Never reachable from agent-facing tools.

        `verdict` is the audit scale: "good", "risks" or "problems". A review with problems still
        counts as human reviewed; the entry's verdict is the worst one any reviewer gave."""
        store, repo = self._require_writable()
        if not by.strip():
            raise LibraryError("a review needs the reviewer's name")
        if verdict is not None and verdict not in VERDICTS:
            raise LibraryError(f"verdict must be one of {list(VERDICTS)}")
        with repo.locked():
            entry = store.get(entry_id)
            if entry is None:
                raise LibraryError(f"unknown entry {entry_id!r}")
            if unreview:
                review = entry.review.model_copy(update={"human_reviewed": False})
                message = f"Withdraw the human review of {entry_id} ({by.strip()})"
            else:
                reviewer = Reviewer(name=by.strip(), at=self.clock.now().astimezone(UTC), note=note.strip(),
                                    verdict=verdict)
                review = entry.review.model_copy(update={"human_reviewed": True,
                                                         "reviewers": [*entry.review.reviewers, reviewer]})
                message = f"Mark {entry_id} human reviewed by {by.strip()}" + (f" ({verdict})" if verdict else "")
            entry = entry.model_copy(update={"review": review})
            sha = repo.commit([store.save(entry), store.write_doc()], message)
        return {"commit": sha, "entry": entry.view()}

    def submit(self, agent_id: str, entry: Any, lean_text: str | None = None) -> Submission:
        store, _ = self._require_writable()
        validated, files = validate_submission(entry, lean_text, agent_id, store.load(),
                                               self.subs.pending_ids(), store.root)
        submission = self.subs.add(agent_id, validated, files)
        self.worker.wake()
        return submission

    def submission(self, submission_id: str) -> Submission | None:
        return self.subs.get(submission_id)

    def process_next(self) -> bool:
        """Check and settle one queued submission. Returns False when the queue is empty."""
        submission = self.subs.claim_next()
        if submission is None:
            return False
        self.process(submission)
        return True

    def process(self, submission: Submission) -> Submission:
        store, repo = self._require_writable()
        entry = Entry.model_validate(submission.entry)
        files = {submission.lean_path: submission.lean_text} if submission.lean_path and submission.lean_text else {}
        checker = self.checker()
        try:
            record = checker.check(entry, files)
        except Exception as error:
            self._discard(checker, files)
            return self.subs.finish(submission.submission_id, "rejected",
                                    error=f"machine check could not run: {type(error).__name__}: {error}")
        if record.status != "machine-checked":
            self._discard(checker, files)
            return self.subs.finish(submission.submission_id, "rejected", check=record,
                                    error=record.diagnostics or "machine check failed")
        entry = entry.model_copy(update={"check": record})
        with repo.locked():
            if store.get(entry.id) is not None:
                self._discard(checker, files)
                return self.subs.finish(submission.submission_id, "rejected", check=record,
                                        error=f"an entry with id {entry.id!r} was added meanwhile")
            paths = []
            for rel, text in files.items():
                path = store.root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
                paths.append(rel)
            paths.append(store.save(entry))
            paths.append(store.write_doc())
            what = "with Lean module " + contributed_module(entry.id) if files else "documenting existing Lean"
            sha = repo.commit(paths, f"Add {entry.kind} {entry.id} from agent {submission.agent_id} ({what})")
        return self.subs.finish(submission.submission_id, "committed", check=record, commit_sha=sha)

    @staticmethod
    def _discard(checker: Checker, files: dict[str, str]) -> None:
        if files and hasattr(checker, "discard"):
            try:
                checker.discard(files)  # type: ignore[attr-defined]
            except Exception:
                pass

    def drain(self) -> int:
        """Process every queued submission synchronously (tests, CLI)."""
        count = 0
        while self.process_next():
            count += 1
        return count

    def bearer(self, app: Any) -> Any:
        return BearerAuthMiddleware(app, self.tokens)

    def mounted(self, prefix: str = "/library") -> Any:
        from pxc.core.hosting import Mounted

        from .server import build_server
        return Mounted(prefix, build_server(library=self), self.bearer if self.writable else None)

    def rest(self) -> Any:
        from .rest import build_rest
        return build_rest(self)

    async def background(self) -> None:
        """Host background task: run the submission worker thread for the app's lifetime."""
        if not self.writable:
            return
        self.worker.start()
        try:
            while True:
                await asyncio.sleep(3600)
        finally:
            await asyncio.to_thread(self.worker.stop)


def mount_rest(app: Any, library: Library, prefix: str = "/library/api") -> None:
    """Mount the REST twin on a Starlette app built by `pxc.core.hosting.build_app`. It is inserted
    first so the `/library` MCP mount does not shadow it."""
    from starlette.routing import Mount
    app.router.routes.insert(0, Mount(prefix, app=library.rest()))


def standalone_app(library: Library) -> Any:
    """MCP at /library/mcp and REST at /library/api in one app (for `pxc library serve`)."""
    from pxc.core.hosting import build_app
    app = build_app([library.mounted()], background=[library.background])
    mount_rest(app, library)
    return app


__all__ = ["Library", "LibraryError", "SubmissionError", "mount_rest", "standalone_app"]
