"""Author sessions: one requested library entry, from the first message to the library's verdict, in SQLite."""
from __future__ import annotations

import json
import re
import secrets
from datetime import datetime
from pathlib import Path
from typing import Any, Literal

from pydantic import Field

from pxc.core.db import Database
from pxc.core.models import Model
from pxc.library.store import ENTRY_ID, pascal

State = Literal["drafting", "thinking", "agreed", "implementing", "implemented", "submitted", "committed",
                "rejected", "failed"]
Mode = Literal["english", "lean"]
BUSY: tuple[str, ...] = ("thinking", "implementing")
FINAL: tuple[str, ...] = ("committed", "rejected", "failed")
START: State = "thinking"
TRANSITIONS: dict[str, dict[str, str]] = {
    "thinking": {
        "drafting": "English, the author wrote a statement or asked (or the run failed or was interrupted)",
        "agreed": "Lean, the statement passes the library's checks",
        "rejected": "Lean, the statement does not pass",
        "failed": "Lean, the check could not run",
    },
    "drafting": {
        "thinking": "the requester answers",
        "agreed": "the requester agrees to a passing statement",
    },
    "agreed": {"implementing": "the requester asks for the proof"},
    "implementing": {
        "implemented": "the proof passes the library's checks here",
        "agreed": "the proof is unfinished, the run failed or a restart interrupted it",
    },
    "implemented": {"submitted": "sent to the library"},
    "submitted": {
        "committed": "the library machine-checked and committed it",
        "rejected": "the library rejected it",
    },
}


class TransitionError(RuntimeError):
    """A state change that TRANSITIONS does not allow: a bug in the author, not a requester's mistake."""


def mermaid() -> str:
    """The session state machine as a Mermaid flowchart, rendered from TRANSITIONS (docs/author.md shows it).
    A flowchart, not a stateDiagram: its lowercase keyword still renders where a viewer lowercases the text,
    and quoted labels keep parentheses and apostrophes as plain text."""
    lines = ["flowchart TD", f"    start([start]) --> {START}"]
    lines += [f'    {src} -->|"{why}"| {dst}' for src, moves in TRANSITIONS.items() for dst, why in moves.items()]
    lines += [f"    {final} --> done([done])" for final in FINAL]
    return "\n".join(lines)


STATEMENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")

MIGRATIONS = ["""
CREATE TABLE sessions (
    session_id TEXT PRIMARY KEY,
    entry_id TEXT NOT NULL,
    state TEXT NOT NULL,
    data TEXT NOT NULL,
    updated_at TEXT NOT NULL);
CREATE INDEX sessions_entry ON sessions (entry_id, state)
"""]


class AuthorError(ValueError):
    pass


class Message(Model):
    role: Literal["requester", "author", "system"]
    text: str
    at: datetime


class Session(Model):
    session_id: str
    mode: Mode
    state: State
    entry_id: str
    title: str
    english: str = ""
    statement: str = "Statement"
    boundary: str = ""
    requester: str = "anonymous"
    spec_text: str = ""
    spec_check: str | None = None
    spec_ok: bool = False
    module_text: str = ""
    impl_check: str | None = None
    messages: list[Message] = Field(default_factory=list)
    history: list[dict[str, Any]] = Field(default_factory=list)
    runs: list[dict[str, Any]] = Field(default_factory=list)
    prompt: dict[str, str] = Field(default_factory=dict)
    submission_id: str | None = None
    library: dict[str, Any] | None = None
    error: str | None = None
    cost: dict[str, Any] = Field(default_factory=dict)
    created_at: datetime
    updated_at: datetime

    @property
    def namespace(self) -> str:
        return f"Dovetail.Library.{pascal(self.entry_id)}"

    @property
    def library_path(self) -> str:
        return f"Dovetail/Library/{pascal(self.entry_id)}.lean"

    @property
    def library_module(self) -> str:
        return self.library_path.removesuffix(".lean").replace("/", ".")

    @property
    def agent(self) -> str:
        return "a" + self.session_id.removeprefix("au_")

    def move(self, to: State) -> None:
        """Change state, only along TRANSITIONS."""
        if to not in TRANSITIONS.get(self.state, {}):
            raise TransitionError(f"session {self.session_id}: no transition {self.state} -> {to}")
        self.state = to

    def view(self, full: bool = False) -> dict[str, Any]:
        data = self.model_dump(mode="json", exclude={"history", "prompt", "runs"})
        data["run_count"] = len(self.runs)
        if not full:
            data["messages"] = data["messages"][-20:]
        data["namespace"] = self.namespace
        data["next"] = {
            "drafting": "answer the author's questions or refine the statement; agree once spec_ok is true",
            "thinking": "the author is revising the statement; poll this session",
            "agreed": "start the implementation",
            "implementing": "the author is writing the proof; poll this session",
            "implemented": "the proof passed the library's own check here; it is being submitted",
            "submitted": "the library is machine-checking the submission; poll this session",
            "committed": "machine-checked and committed by the library (not human reviewed)",
            "rejected": "the statement is not compatible with the current library, or the library refused it",
            "failed": "the author could not finish; see error",
        }[self.state]
        return data


def new_session(mode: Mode, entry_id: str, title: str, now: datetime, **fields: Any) -> Session:
    if not ENTRY_ID.fullmatch(entry_id) or len(entry_id) > 80:
        raise AuthorError(f"entry_id must be a lowercase slug (a-z, 0-9, '-'), at most 80 chars: {entry_id!r}")
    if not title.strip():
        raise AuthorError("title is required")
    statement = fields.get("statement") or "Statement"
    if not STATEMENT.fullmatch(statement) or statement == "holds":
        raise AuthorError(f"statement must be a plain Lean identifier other than `holds`: {statement!r}")
    return Session(session_id="au_" + secrets.token_hex(6), mode=mode, state=START, entry_id=entry_id,
                   title=title.strip(), created_at=now, updated_at=now, **{**fields, "statement": statement})


class SessionStore:
    def __init__(self, path: str | Path):
        self.db = Database(path, MIGRATIONS)

    def put(self, session: Session) -> Session:
        self.db.execute(
            "INSERT INTO sessions (session_id, entry_id, state, data, updated_at) VALUES (?, ?, ?, ?, ?) "
            "ON CONFLICT(session_id) DO UPDATE SET state = excluded.state, data = excluded.data, "
            "updated_at = excluded.updated_at",
            (session.session_id, session.entry_id, session.state, session.model_dump_json(),
             session.updated_at.isoformat()))
        return session

    def get(self, session_id: str) -> Session | None:
        row = self.db.one("SELECT data FROM sessions WHERE session_id = ?", (session_id,))
        return Session.model_validate(json.loads(row["data"])) if row else None

    def list(self, limit: int = 50) -> list[Session]:
        rows = self.db.all("SELECT data FROM sessions ORDER BY updated_at DESC LIMIT ?", (limit,))
        return [Session.model_validate(json.loads(r["data"])) for r in rows]

    def active_with_entry(self, entry_id: str) -> list[str]:
        marks = ",".join("?" * len(FINAL))
        rows = self.db.all(f"SELECT session_id FROM sessions WHERE entry_id = ? AND state NOT IN ({marks})",
                           (entry_id, *FINAL))
        return [r["session_id"] for r in rows]

    def interrupted(self) -> list[Session]:
        marks = ",".join("?" * len(BUSY))
        rows = self.db.all(f"SELECT data FROM sessions WHERE state IN ({marks})", BUSY)
        return [Session.model_validate(json.loads(r["data"])) for r in rows]
