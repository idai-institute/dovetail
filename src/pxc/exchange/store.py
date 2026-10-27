"""SQLite persistence for the exchange. Methods are synchronous; group writes in `transaction()`."""
from __future__ import annotations

import json
from collections.abc import Generator
from contextlib import contextmanager
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

from pydantic import TypeAdapter

from pxc.core.db import Database
from pxc.core.digest import canonical, digest
from pxc.core.models import (TERMINAL, AgentCard, Agreement, Event, EventKind, ExecutorRef,
                             Message, Negotiation, Package, Proposal, Review, RunRecord, Spec,
                             SpecSource, State, Terms)

MIGRATIONS = [
    """
    CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
    CREATE TABLE providers (agent_id TEXT PRIMARY KEY, card TEXT NOT NULL, updated_at TEXT NOT NULL);
    CREATE TABLE negotiations (
        neg_id TEXT PRIMARY KEY, client TEXT NOT NULL, provider TEXT NOT NULL, title TEXT NOT NULL,
        state TEXT NOT NULL, deadline_at TEXT, spec_version INTEGER NOT NULL, round INTEGER NOT NULL,
        decline TEXT, created_at TEXT NOT NULL, updated_at TEXT NOT NULL);
    CREATE INDEX negotiations_client ON negotiations (client);
    CREATE INDEX negotiations_provider ON negotiations (provider);
    CREATE INDEX negotiations_deadline ON negotiations (deadline_at) WHERE deadline_at IS NOT NULL;
    CREATE TABLE specs (
        neg_id TEXT NOT NULL REFERENCES negotiations (neg_id), version INTEGER NOT NULL,
        english TEXT NOT NULL, source TEXT NOT NULL, source_sha256 TEXT NOT NULL, seal_sha256 TEXT,
        created_at TEXT NOT NULL, PRIMARY KEY (neg_id, version));
    CREATE TABLE packages (sha256 TEXT PRIMARY KEY, body TEXT NOT NULL, size INTEGER NOT NULL);
    CREATE TABLE proposals (
        neg_id TEXT NOT NULL REFERENCES negotiations (neg_id), round INTEGER NOT NULL,
        spec_version INTEGER NOT NULL, package_sha256 TEXT NOT NULL REFERENCES packages (sha256),
        executor TEXT, notes TEXT NOT NULL, at TEXT NOT NULL, PRIMARY KEY (neg_id, round));
    CREATE TABLE messages (
        message_id INTEGER PRIMARY KEY AUTOINCREMENT,
        neg_id TEXT NOT NULL REFERENCES negotiations (neg_id), sender TEXT NOT NULL,
        text TEXT NOT NULL, at TEXT NOT NULL);
    CREATE INDEX messages_neg ON messages (neg_id, message_id);
    CREATE TABLE reviews (
        review_id TEXT PRIMARY KEY, neg_id TEXT NOT NULL REFERENCES negotiations (neg_id),
        requested_by TEXT NOT NULL, summary TEXT NOT NULL, status TEXT NOT NULL, note TEXT NOT NULL,
        requested_at TEXT NOT NULL, decided_at TEXT);
    CREATE INDEX reviews_neg ON reviews (neg_id, requested_at);
    CREATE TABLE agreements (
        neg_id TEXT PRIMARY KEY REFERENCES negotiations (neg_id), round INTEGER NOT NULL,
        spec_version INTEGER NOT NULL, spec_source_sha256 TEXT NOT NULL,
        package_sha256 TEXT NOT NULL, executor TEXT, executor_id TEXT, at TEXT NOT NULL);
    CREATE INDEX agreements_executor ON agreements (executor_id);
    CREATE TABLE events (
        event_id INTEGER PRIMARY KEY AUTOINCREMENT,
        neg_id TEXT NOT NULL REFERENCES negotiations (neg_id), kind TEXT NOT NULL,
        actor TEXT NOT NULL, data TEXT NOT NULL, at TEXT NOT NULL);
    CREATE INDEX events_neg ON events (neg_id, event_id)
    """,
    # Standing agreements: proposal terms, agreement expiry and quota, closure, and numbered runs.
    """
    ALTER TABLE proposals ADD COLUMN terms TEXT;
    ALTER TABLE agreements ADD COLUMN expires_at TEXT;
    ALTER TABLE agreements ADD COLUMN max_runs INTEGER;
    ALTER TABLE negotiations ADD COLUMN closed TEXT;
    CREATE TABLE runs (
        neg_id TEXT NOT NULL REFERENCES negotiations (neg_id), run INTEGER NOT NULL,
        status TEXT NOT NULL, requested_by TEXT NOT NULL, summary TEXT NOT NULL,
        output_sha256 TEXT, opened_at TEXT NOT NULL, updated_at TEXT NOT NULL,
        PRIMARY KEY (neg_id, run))
    """,
]

_TERMINAL = tuple(sorted(TERMINAL))
_NOT_TERMINAL = f"state NOT IN ({', '.join('?' * len(_TERMINAL))})"


def ts(value: datetime) -> str:
    """Fixed-width UTC timestamps, so SQL string comparison orders them correctly."""
    if value.tzinfo is None:
        raise ValueError("timestamps must be timezone-aware")
    return value.astimezone(UTC).isoformat(timespec="microseconds")


def dt(value: str) -> datetime:
    return datetime.fromisoformat(value)


def opt_dt(value: str | None) -> datetime | None:
    return datetime.fromisoformat(value) if value else None


_DATETIME = TypeAdapter(datetime)


def iso(value: datetime | str | None) -> str | None:
    """A timestamp as models serialize it in JSON (what clients see)."""
    if isinstance(value, str):
        value = dt(value)
    return _DATETIME.dump_python(value, mode="json") if value else None


def _json(value: Any) -> str:
    return canonical(value).decode()


class ExchangeStore:
    def __init__(self, db: Database | str | Path, exchange_id: str):
        self.db = db if isinstance(db, Database) else Database(db)
        self.db.migrate(MIGRATIONS)
        self.exchange_id = exchange_id
        with self.db.transaction():
            row = self.db.one("SELECT value FROM meta WHERE key = 'exchange_id'")
            if row is None:
                self.db.execute("INSERT INTO meta VALUES ('exchange_id', ?)", (exchange_id,))
            elif row["value"] != exchange_id:
                raise ValueError(f"database belongs to exchange {row['value']!r}, not {exchange_id!r}")

    @contextmanager
    def transaction(self) -> Generator[None]:
        with self.db.transaction():
            yield

    # --- directory ----------------------------------------------------------------------------

    def put_card(self, card: AgentCard, at: datetime) -> None:
        self.db.execute("INSERT OR REPLACE INTO providers VALUES (?, ?, ?)",
                        (card.agent_id, _json(card), ts(at)))

    def card(self, agent_id: str) -> AgentCard | None:
        row = self.db.one("SELECT card FROM providers WHERE agent_id = ?", (agent_id,))
        return AgentCard.model_validate_json(row["card"]) if row else None

    def cards(self) -> list[AgentCard]:
        return [AgentCard.model_validate_json(r["card"])
                for r in self.db.all("SELECT card FROM providers ORDER BY agent_id")]

    # --- negotiations -------------------------------------------------------------------------

    def exists(self, neg_id: str) -> bool:
        return self.db.one("SELECT 1 FROM negotiations WHERE neg_id = ?", (neg_id,)) is not None

    def insert_negotiation(self, neg_id: str, client: str, provider: str, title: str, state: State,
                           deadline_at: datetime | None, at: datetime) -> None:
        """A new negotiation starts at spec version 1 with no proposals."""
        self.db.execute(
            "INSERT INTO negotiations (neg_id, client, provider, title, state, deadline_at, spec_version, "
            "round, decline, created_at, updated_at) VALUES (?, ?, ?, ?, ?, ?, 1, 0, NULL, ?, ?)",
            (neg_id, client, provider, title, state, deadline_at and ts(deadline_at), ts(at), ts(at)))

    def update_negotiation(self, neg_id: str, at: datetime, **fields: Any) -> None:
        """Set `state`, `deadline_at`, `spec_version`, `round`, `decline` or `closed`; touch `updated_at`."""
        values = {"updated_at": ts(at)}
        for key, value in fields.items():
            if key == "deadline_at":
                value = value and ts(value)
            elif key in ("decline", "closed"):
                value = value and _json(value)
            values[key] = value
        sets = ", ".join(f"{key} = ?" for key in values)
        self.db.execute(f"UPDATE negotiations SET {sets} WHERE neg_id = ?", (*values.values(), neg_id))

    def row(self, neg_id: str) -> dict[str, Any] | None:
        """The negotiation's scalar fields plus `executor_id` of its agreement, if any."""
        row = self.db.one(
            "SELECT n.*, a.executor_id FROM negotiations n "
            "LEFT JOIN agreements a ON a.neg_id = n.neg_id WHERE n.neg_id = ?", (neg_id,))
        if row is None:
            return None
        out = dict(row)
        out["state"] = State(out["state"])
        out["deadline_at"] = opt_dt(out["deadline_at"])
        return out

    def negotiation(self, neg_id: str) -> Negotiation | None:
        row = self.db.one("SELECT * FROM negotiations WHERE neg_id = ?", (neg_id,))
        if row is None:
            return None
        return Negotiation(
            neg_id=neg_id, exchange_id=self.exchange_id, client=row["client"],
            provider=row["provider"], title=row["title"], state=State(row["state"]),
            deadline_at=opt_dt(row["deadline_at"]), spec_version=row["spec_version"], round=row["round"],
            specs=self.specs(neg_id), proposals=self.proposals(neg_id),
            messages=self.messages(neg_id), reviews=self.reviews(neg_id),
            agreement=self.agreement(neg_id, row["client"], row["provider"]),
            runs=self.runs(neg_id),
            decline=json.loads(row["decline"]) if row["decline"] else None,
            closed=json.loads(row["closed"]) if row["closed"] else None,
            created_at=dt(row["created_at"]), updated_at=dt(row["updated_at"]))

    def summaries(self, agent: str, state: str = "", role: str = "") -> list[dict[str, Any]]:
        clauses = {"client": "n.client = :a", "provider": "n.provider = :a",
                   "executor": "a.executor_id = :a"}
        where = clauses[role] if role else "(" + " OR ".join(clauses.values()) + ")"
        if state:
            where += " AND n.state = :s"
        rows = self.db.all(
            "SELECT n.neg_id, n.title, n.state, n.client, n.provider, n.deadline_at, n.round, "
            "n.spec_version FROM negotiations n LEFT JOIN agreements a ON a.neg_id = n.neg_id "
            f"WHERE {where} ORDER BY n.updated_at DESC, n.neg_id", {"a": agent, "s": state})
        return [dict(r) | {"deadline_at": iso(r["deadline_at"])} for r in rows]

    def overdue(self, now: datetime, neg_id: str | None = None) -> list[dict[str, Any]]:
        sql = (f"SELECT neg_id, state, deadline_at FROM negotiations WHERE {_NOT_TERMINAL} "
               "AND deadline_at IS NOT NULL AND deadline_at < ?")
        params: list[Any] = [*_TERMINAL, ts(now)]
        if neg_id is not None:
            sql += " AND neg_id = ?"
            params.append(neg_id)
        return [dict(r) for r in self.db.all(sql + " ORDER BY deadline_at", params)]

    # --- specs and proposals ------------------------------------------------------------------

    def insert_spec(self, neg_id: str, spec: Spec, at: datetime) -> None:
        self.db.execute("INSERT INTO specs VALUES (?, ?, ?, ?, ?, ?, ?)",
                        (neg_id, spec.version, spec.english, _json(spec.source), spec.source_sha256,
                         spec.seal_sha256, ts(at)))

    def _spec(self, row: Any) -> Spec:
        return Spec(version=row["version"], english=row["english"],
                    source=SpecSource.model_validate_json(row["source"]),
                    source_sha256=row["source_sha256"], seal_sha256=row["seal_sha256"])

    def specs(self, neg_id: str) -> list[Spec]:
        rows = self.db.all("SELECT * FROM specs WHERE neg_id = ? ORDER BY version", (neg_id,))
        return [self._spec(r) for r in rows]

    def spec(self, neg_id: str, version: int) -> Spec | None:
        row = self.db.one("SELECT * FROM specs WHERE neg_id = ? AND version = ?", (neg_id, version))
        return self._spec(row) if row else None

    def insert_proposal(self, neg_id: str, round: int, spec_version: int, package: Package,
                        executor: ExecutorRef | None, notes: str, at: datetime, terms: Terms) -> str:
        body = _json(package)
        sha = digest(package)
        self.db.execute("INSERT OR IGNORE INTO packages VALUES (?, ?, ?)", (sha, body, len(body)))
        self.db.execute("INSERT INTO proposals (neg_id, round, spec_version, package_sha256, executor, "
                        "notes, at, terms) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                        (neg_id, round, spec_version, sha, executor and _json(executor), notes, ts(at),
                         _json(terms)))
        return sha

    def _proposal(self, row: Any) -> Proposal:
        return Proposal(round=row["round"], package_sha256=row["package_sha256"],
                        executor=ExecutorRef.model_validate_json(row["executor"]) if row["executor"] else None,
                        terms=Terms.model_validate_json(row["terms"]) if row["terms"] else Terms(),
                        notes=row["notes"], at=dt(row["at"]))

    def proposals(self, neg_id: str) -> list[Proposal]:
        rows = self.db.all("SELECT * FROM proposals WHERE neg_id = ? ORDER BY round", (neg_id,))
        return [self._proposal(r) for r in rows]

    def proposal(self, neg_id: str, round: int) -> tuple[Proposal, dict[str, Any]] | None:
        """The proposal and its package as stored (canonical JSON decoded, so its digest matches)."""
        row = self.db.one("SELECT p.*, k.body FROM proposals p JOIN packages k ON k.sha256 = "
                          "p.package_sha256 WHERE p.neg_id = ? AND p.round = ?", (neg_id, round))
        return (self._proposal(row), json.loads(row["body"])) if row else None

    # --- messages, reviews, agreements --------------------------------------------------------

    def insert_message(self, neg_id: str, message: Message) -> None:
        self.db.execute("INSERT INTO messages (neg_id, sender, text, at) VALUES (?, ?, ?, ?)",
                        (neg_id, message.sender, message.text, ts(message.at)))

    def messages(self, neg_id: str) -> list[Message]:
        rows = self.db.all("SELECT * FROM messages WHERE neg_id = ? ORDER BY message_id", (neg_id,))
        return [Message(sender=r["sender"], text=r["text"], at=dt(r["at"])) for r in rows]

    def put_review(self, neg_id: str, review: Review) -> None:
        self.db.execute("INSERT OR REPLACE INTO reviews VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                        (review.review_id, neg_id, review.requested_by, review.summary, review.status,
                         review.note, ts(review.requested_at),
                         review.decided_at and ts(review.decided_at)))

    def _review(self, row: Any) -> Review:
        return Review(review_id=row["review_id"], requested_by=row["requested_by"],
                      summary=row["summary"], status=row["status"], note=row["note"],
                      requested_at=dt(row["requested_at"]), decided_at=opt_dt(row["decided_at"]))

    def reviews(self, neg_id: str) -> list[Review]:
        rows = self.db.all("SELECT * FROM reviews WHERE neg_id = ? ORDER BY requested_at, rowid",
                           (neg_id,))
        return [self._review(r) for r in rows]

    def review(self, neg_id: str, review_id: str) -> Review | None:
        row = self.db.one("SELECT * FROM reviews WHERE neg_id = ? AND review_id = ?",
                          (neg_id, review_id))
        return self._review(row) if row else None

    def insert_agreement(self, agreement: Agreement) -> None:
        executor = agreement.executor
        self.db.execute("INSERT INTO agreements (neg_id, round, spec_version, spec_source_sha256, "
                        "package_sha256, executor, executor_id, at, expires_at, max_runs) "
                        "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                        (agreement.neg_id, agreement.round, agreement.spec_version,
                         agreement.spec_source_sha256, agreement.package_sha256,
                         executor and _json(executor), executor and executor.executor_id,
                         ts(agreement.at), ts(agreement.expires_at), agreement.max_runs))

    def agreement(self, neg_id: str, client: str, provider: str) -> Agreement | None:
        row = self.db.one("SELECT * FROM agreements WHERE neg_id = ?", (neg_id,))
        if row is None:
            return None
        return Agreement(
            exchange_id=self.exchange_id, neg_id=neg_id, round=row["round"],
            spec_version=row["spec_version"], spec_source_sha256=row["spec_source_sha256"],
            package_sha256=row["package_sha256"],
            executor=ExecutorRef.model_validate_json(row["executor"]) if row["executor"] else None,
            client=client, provider=provider, at=dt(row["at"]),
            expires_at=dt(row["expires_at"]) if row["expires_at"] else dt(row["at"]),
            max_runs=row["max_runs"])

    # --- runs ---------------------------------------------------------------------------------

    def insert_run(self, neg_id: str, requested_by: str, at: datetime) -> RunRecord:
        """The next run number for this agreement, status `opened`."""
        row = self.db.one("SELECT COALESCE(MAX(run), 0) AS last FROM runs WHERE neg_id = ?", (neg_id,))
        number = int(row["last"]) + 1
        self.db.execute("INSERT INTO runs VALUES (?, ?, 'opened', ?, '', NULL, ?, ?)",
                        (neg_id, number, requested_by, ts(at), ts(at)))
        found = self.run(neg_id, number)
        assert found is not None
        return found

    def update_run(self, neg_id: str, number: int, at: datetime, *, status: str, summary: str,
                   output_sha256: str | None) -> None:
        self.db.execute("UPDATE runs SET status = ?, summary = ?, output_sha256 = ?, updated_at = ? "
                        "WHERE neg_id = ? AND run = ?", (status, summary, output_sha256, ts(at), neg_id, number))

    def _run(self, row: Any) -> RunRecord:
        return RunRecord(run=row["run"], status=row["status"], requested_by=row["requested_by"],
                         summary=row["summary"], output_sha256=row["output_sha256"],
                         opened_at=dt(row["opened_at"]), updated_at=dt(row["updated_at"]))

    def runs(self, neg_id: str) -> list[RunRecord]:
        return [self._run(r) for r in self.db.all("SELECT * FROM runs WHERE neg_id = ? ORDER BY run", (neg_id,))]

    def run(self, neg_id: str, number: int) -> RunRecord | None:
        row = self.db.one("SELECT * FROM runs WHERE neg_id = ? AND run = ?", (neg_id, number))
        return self._run(row) if row else None

    # --- events -------------------------------------------------------------------------------

    def insert_event(self, neg_id: str, kind: EventKind, actor: str, data: dict[str, Any],
                     at: datetime) -> Event:
        cursor = self.db.execute("INSERT INTO events (neg_id, kind, actor, data, at) VALUES (?, ?, ?, ?, ?)",
                                 (neg_id, kind, actor, _json(data), ts(at)))
        assert cursor.lastrowid is not None
        return Event(event_id=cursor.lastrowid, exchange_id=self.exchange_id, neg_id=neg_id, kind=kind,
                     actor=actor, data=data, at=at)

    def events_for(self, agent: str, after: int = 0, limit: int = 100) -> list[Event]:
        """Events of negotiations where `agent` is a party or the agreement's executor."""
        rows = self.db.all(
            "SELECT e.* FROM events e JOIN negotiations n ON n.neg_id = e.neg_id "
            "LEFT JOIN agreements a ON a.neg_id = e.neg_id "
            "WHERE e.event_id > ? AND (n.client = ? OR n.provider = ? OR a.executor_id = ?) "
            "ORDER BY e.event_id LIMIT ?", (after, agent, agent, agent, limit))
        return [Event(event_id=r["event_id"], exchange_id=self.exchange_id, neg_id=r["neg_id"],
                      kind=EventKind(r["kind"]), actor=r["actor"], data=json.loads(r["data"]),
                      at=dt(r["at"])) for r in rows]
