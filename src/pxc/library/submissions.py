"""Agent submissions: validation, a durable SQLite queue and a background worker.

A submission is either
  (a) a new entry with a new Lean module (`lean_text`), placed at `Dovetail/Library/<PascalSlug>.lean`
      with namespace `Dovetail.Library.<PascalSlug>`, or
  (b) an entry documenting declarations that already exist in the Dovetail tree (no Lean text).

`submit` validates and queues (status `queued`) and returns at once. The worker machine-checks
queued submissions one at a time; on success the library commits the entry (+ module) and the
regenerated doc to `library/proposals` (status `committed`), otherwise the submission is
`rejected` with the Lean diagnostics and nothing is committed. Status survives restarts:
submissions left `checking` by a crash go back to `queued`.
"""
from __future__ import annotations

import hashlib
import json
import re
import secrets
import threading
from collections.abc import Callable
from datetime import datetime
from pathlib import Path
from typing import Any, Literal

from pydantic import ValidationError

from pxc.core.clock import Clock, SystemClock
from pxc.core.db import Database
from pxc.core.models import Model

from .leanindex import index_text
from .store import SUBMITTABLE_KINDS, CheckRecord, Entry, Review, contributed_module, pascal

MAX_LEAN_CHARS = 64_000
MAX_ENTRY_CHARS = 32_000
# Commands that run code or weaken checking at elaboration time; refused in contributed modules.
FORBIDDEN = re.compile(
    r"(?<![A-Za-z0-9_.'])(#eval|#exit|run_cmd|run_elab|run_meta|initialize|builtin_initialize|elab|elab_rules|macro|"
    r"macro_rules|syntax|declare_syntax_cat|unsafe|axiom|sorry|admit|set_option|implemented_by|extern|"
    r"import\s+Lean)\b")
IMPORT = re.compile(r"^\s*import\s+(\S+)\s*$", re.MULTILINE)
ALLOWED_IMPORTS = re.compile(r"^(Dovetail|Mathlib)(\.[A-Za-z_][A-Za-z0-9_]*)+$|^Mathlib$")

MIGRATIONS = ["""
CREATE TABLE submissions (
    submission_id TEXT PRIMARY KEY,
    agent_id TEXT NOT NULL,
    entry_id TEXT NOT NULL,
    kind TEXT NOT NULL,
    entry_json TEXT NOT NULL,
    lean_path TEXT,
    lean_text TEXT,
    status TEXT NOT NULL,
    check_json TEXT,
    error TEXT,
    commit_sha TEXT,
    created_at TEXT NOT NULL,
    updated_at TEXT NOT NULL);
CREATE INDEX submissions_status ON submissions (status, created_at);
CREATE TABLE admin_tokens (
    token_sha256 TEXT PRIMARY KEY,
    name TEXT NOT NULL,
    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP)
"""]

Status = Literal["queued", "checking", "committed", "rejected"]
LIVE = ("queued", "checking")


class SubmissionError(ValueError):
    pass


class Submission(Model):
    submission_id: str
    agent_id: str
    entry_id: str
    kind: str
    status: Status
    entry: dict[str, Any]
    lean_path: str | None = None
    lean_text: str | None = None
    check: CheckRecord | None = None
    error: str | None = None  # why it was rejected (with Lean diagnostics)
    commit_sha: str | None = None
    created_at: datetime
    updated_at: datetime

    def view(self, with_text: bool = False) -> dict[str, Any]:
        data = self.model_dump(mode="json", exclude={"lean_text"} if not with_text else set())
        data["note"] = {
            "queued": "waiting for the Lean machine check",
            "checking": "the Lean machine check is running",
            "committed": "machine-checked and committed to library/proposals — not human reviewed",
            "rejected": "rejected; nothing was committed (see error)"}[self.status]
        return data


# --- validation ---------------------------------------------------------------------------------

def validate_submission(data: Any, lean_text: str | None, agent_id: str, existing: dict[str, Entry],
                        pending: set[str], tree_root: Path) -> tuple[Entry, dict[str, str]]:
    """Check a submitted entry without Lean. Returns the normalised entry and the Lean files to add.

    The library sets `source`, `check` and `review` itself; a submission claiming a human review
    is refused (agents must not mark their own work reviewed)."""
    if not isinstance(data, dict):
        raise SubmissionError("entry must be a JSON object")
    if len(json.dumps(data, default=str)) > MAX_ENTRY_CHARS:
        raise SubmissionError(f"entry is larger than {MAX_ENTRY_CHARS} characters")
    review = data.get("review")
    if isinstance(review, dict) and review.get("human_reviewed"):
        raise SubmissionError("agents cannot mark entries human reviewed; leave `review` out")
    if data.get("kind") not in SUBMITTABLE_KINDS:
        raise SubmissionError(f"kind must be one of {list(SUBMITTABLE_KINDS)} (templates are curated)")
    if "template" in data and data["template"] is not None:
        raise SubmissionError("submissions cannot carry a template")
    clean = {k: v for k, v in data.items() if k not in ("source", "check", "review", "status_label")}
    clean |= {"source": f"agent:{agent_id}", "check": CheckRecord().model_dump(), "review": Review().model_dump()}
    try:
        entry = Entry.model_validate(clean)
    except ValidationError as error:
        detail = "; ".join(f"{'.'.join(map(str, e['loc'])) or 'entry'}: {e['msg']}" for e in error.errors())
        raise SubmissionError(f"invalid entry: {detail}") from None
    if entry.id in existing:
        raise SubmissionError(f"an entry with id {entry.id!r} already exists")
    if entry.id in pending:
        raise SubmissionError(f"a submission for id {entry.id!r} is already queued")
    if entry.kind == "proof" and not entry.boundary.strip():
        raise SubmissionError("proof entries need a `boundary` (what the theorem does not cover)")
    if not entry.lean:
        raise SubmissionError("an entry must declare at least one Lean name in `lean`")
    unknown = [r for r in entry.related if r not in existing]
    if unknown:
        raise SubmissionError(f"related ids do not exist: {unknown}")

    module_path = contributed_module(entry.id)
    namespace = f"Dovetail.Library.{pascal(entry.id)}"
    files: dict[str, str] = {}
    if lean_text is not None and lean_text.strip():
        files[module_path] = _check_lean_text(lean_text, module_path, namespace, tree_root)
        index = index_text(lean_text, module_path)
    else:
        index = None
    for decl in entry.lean:
        if decl.module == module_path:
            if index is None:
                raise SubmissionError(f"{decl.name} names the new module {module_path} but no lean_text was given")
            if decl.kind == "module":
                if decl.name != index.module:
                    raise SubmissionError(f"module name must be {index.module}")
                continue
            if not decl.name.startswith(namespace + "."):
                raise SubmissionError(f"new declarations must live in namespace {namespace}: {decl.name}")
            pool = index.declarations if decl.kind == "declaration" else index.namespaces
            if decl.name not in pool:
                raise SubmissionError(f"{decl.name} is not declared in the submitted module "
                                      f"(declared: {sorted(index.declarations)[:20]})")
        else:
            if not (tree_root / decl.module).is_file():
                raise SubmissionError(f"{decl.module} does not exist in the Dovetail tree")
    if files and not any(d.module == module_path for d in entry.lean):
        raise SubmissionError(f"lean_text was given but no `lean` item names {module_path}")
    return entry, files


def _check_lean_text(text: str, module_path: str, namespace: str, tree_root: Path) -> str:
    if len(text) > MAX_LEAN_CHARS:
        raise SubmissionError(f"lean_text is larger than {MAX_LEAN_CHARS} characters")
    from .leanindex import strip_comments
    code = strip_comments(text)
    if m := FORBIDDEN.search(code):
        raise SubmissionError(f"lean_text uses `{m.group(1)}`, which contributed modules may not use")
    for name in IMPORT.findall(code):
        if not ALLOWED_IMPORTS.fullmatch(name) or name.startswith("Dovetail.Exchange"):
            raise SubmissionError(f"import {name}: only Dovetail.* (not Dovetail.Exchange.*) and Mathlib.* "
                                  "modules may be imported")
        if name.startswith("Dovetail.") and not (tree_root / (name.replace(".", "/") + ".lean")).is_file():
            raise SubmissionError(f"import {name}: no such module in the Dovetail tree")
    if not re.search(rf"^\s*namespace\s+{re.escape(namespace)}\s*$", code, re.MULTILINE):
        raise SubmissionError(f"lean_text must declare its contents inside `namespace {namespace}`")
    if (tree_root / module_path).exists():
        raise SubmissionError(f"{module_path} already exists")
    return text if text.endswith("\n") else text + "\n"


# --- durable queue ------------------------------------------------------------------------------

def token_hash(token: str) -> str:
    return hashlib.sha256(token.encode()).hexdigest()


class SubmissionDB:
    def __init__(self, db: Database | str | Path, clock: Clock | None = None):
        self.db = db if isinstance(db, Database) else Database(db, MIGRATIONS)
        if isinstance(db, Database):
            self.db.migrate(MIGRATIONS)
        self.clock = clock or SystemClock()
        # crash recovery: a check that was running when the process died is re-queued
        self.db.execute("UPDATE submissions SET status = 'queued' WHERE status = 'checking'")

    def _now(self) -> str:
        return self.clock.now().isoformat()

    def add(self, agent_id: str, entry: Entry, files: dict[str, str]) -> Submission:
        sid = "sub_" + secrets.token_hex(6)
        now = self._now()
        lean_path, lean_text = next(iter(files.items()), (None, None))
        self.db.execute(
            "INSERT INTO submissions (submission_id, agent_id, entry_id, kind, entry_json, lean_path, lean_text, "
            "status, created_at, updated_at) VALUES (?, ?, ?, ?, ?, ?, ?, 'queued', ?, ?)",
            (sid, agent_id, entry.id, entry.kind, entry.model_dump_json(), lean_path, lean_text, now, now))
        got = self.get(sid)
        assert got is not None
        return got

    def get(self, submission_id: str) -> Submission | None:
        row = self.db.one("SELECT * FROM submissions WHERE submission_id = ?", (submission_id,))
        return self._from_row(row) if row else None

    def list(self, status: str = "", agent_id: str = "", limit: int = 100) -> list[Submission]:
        sql, args = "SELECT * FROM submissions WHERE 1=1", []
        if status:
            sql, args = sql + " AND status = ?", args + [status]
        if agent_id:
            sql, args = sql + " AND agent_id = ?", args + [agent_id]
        rows = self.db.all(sql + " ORDER BY created_at DESC, rowid DESC LIMIT ?", (*args, limit))
        return [self._from_row(r) for r in rows]

    def pending_ids(self) -> set[str]:
        rows = self.db.all("SELECT entry_id FROM submissions WHERE status IN ('queued', 'checking')")
        return {r["entry_id"] for r in rows}

    def claim_next(self) -> Submission | None:
        """Atomically move the oldest queued submission to `checking`."""
        with self.db.transaction() as conn:
            row = conn.execute("SELECT submission_id FROM submissions WHERE status = 'queued' "
                               "ORDER BY created_at, rowid LIMIT 1").fetchone()
            if row is None:
                return None
            conn.execute("UPDATE submissions SET status = 'checking', updated_at = ? WHERE submission_id = ?",
                         (self._now(), row["submission_id"]))
        return self.get(row["submission_id"])

    def finish(self, submission_id: str, status: Status, check: CheckRecord | None = None,
               error: str | None = None, commit_sha: str | None = None) -> Submission:
        self.db.execute(
            "UPDATE submissions SET status = ?, check_json = ?, error = ?, commit_sha = ?, updated_at = ? "
            "WHERE submission_id = ?",
            (status, check.model_dump_json() if check else None, error, commit_sha, self._now(), submission_id))
        got = self.get(submission_id)
        assert got is not None
        return got

    def queued_count(self) -> int:
        row = self.db.one("SELECT COUNT(*) AS n FROM submissions WHERE status = 'queued'")
        return int(row["n"]) if row else 0

    @staticmethod
    def _from_row(row: Any) -> Submission:
        return Submission(
            submission_id=row["submission_id"], agent_id=row["agent_id"], entry_id=row["entry_id"],
            kind=row["kind"], status=row["status"], entry=json.loads(row["entry_json"]),
            lean_path=row["lean_path"], lean_text=row["lean_text"],
            check=CheckRecord.model_validate_json(row["check_json"]) if row["check_json"] else None,
            error=row["error"], commit_sha=row["commit_sha"],
            created_at=datetime.fromisoformat(row["created_at"]),
            updated_at=datetime.fromisoformat(row["updated_at"]))

    # admin tokens live in the same database (agent tokens use pxc.core.auth.TokenStore)
    def issue_admin(self, name: str, token: str | None = None) -> str:
        if not name.strip():
            raise ValueError("admin name must not be empty")
        token = token or "adm_" + secrets.token_urlsafe(24)
        self.db.execute("INSERT OR REPLACE INTO admin_tokens (token_sha256, name) VALUES (?, ?)",
                        (token_hash(token), name.strip()))
        return token

    def admin_for(self, token: str | None) -> str | None:
        if not token:
            return None
        row = self.db.one("SELECT name FROM admin_tokens WHERE token_sha256 = ?", (token_hash(token),))
        return row["name"] if row else None


class Worker:
    """Runs `process_next()` in one daemon thread until stopped. `wake()` after each submit."""

    def __init__(self, process_next: Callable[[], bool], idle_s: float = 5.0):
        self.process_next, self.idle_s = process_next, idle_s
        self._event = threading.Event()
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self.last_error: str | None = None

    def start(self) -> None:
        if self._thread is None or not self._thread.is_alive():
            self._stop.clear()
            self._thread = threading.Thread(target=self._loop, name="pxc-library-worker", daemon=True)
            self._thread.start()

    def wake(self) -> None:
        self._event.set()

    def stop(self, timeout_s: float | None = 5.0) -> None:
        self._stop.set()
        self._event.set()
        if self._thread is not None:
            self._thread.join(timeout_s)

    @property
    def running(self) -> bool:
        return self._thread is not None and self._thread.is_alive()

    def _loop(self) -> None:
        while not self._stop.is_set():
            try:
                worked = self.process_next()
            except Exception as error:  # keep the worker alive; the submission records the failure
                self.last_error, worked = f"{type(error).__name__}: {error}", False
            if not worked:
                self._event.wait(self.idle_s)
                self._event.clear()
