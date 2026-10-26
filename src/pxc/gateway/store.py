"""Party-local gateway state in `state/<agent>/gateway.db`.

- drafts:       client specs before they are posed (the neg_id is chosen locally)
- seals:        sealed spec versions per (neg_id, spec_version, owner). owner="self" rows are the
                client's OWN seals, the only spec digests its accept gate trusts; owner="peer" rows are
                a provider's local seal of the client's spec, used for self-checks
- receipts:     CheckReceipts keyed by (package_sha256, spec_source_sha256); purpose "verify"
                (client) or "self_check" (provider)
- packages:     provider package drafts per (neg_id, round)
- negotiations: which exchange each negotiation lives on
- reviews:      cache of human reviews seen on the exchange
- audit:        every gated decision
- cursors, sessions: event cursors per exchange and lean_author session ids
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from ..core.clock import Clock
from ..core.db import Database
from ..core.models import CheckReceipt, LibraryRef, Package, Review, SealResult, SpecSource

MIGRATIONS = ["""
CREATE TABLE drafts (
    neg_id TEXT PRIMARY KEY, provider TEXT NOT NULL, title TEXT NOT NULL, english TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'draft', exchange_id TEXT,
    created_at TEXT NOT NULL, updated_at TEXT NOT NULL);
CREATE TABLE seals (
    neg_id TEXT NOT NULL, spec_version INTEGER NOT NULL, owner TEXT NOT NULL,
    source_sha256 TEXT NOT NULL, spec_source TEXT NOT NULL, seal TEXT, english TEXT NOT NULL DEFAULT '',
    posted INTEGER NOT NULL DEFAULT 0, created_at TEXT NOT NULL,
    PRIMARY KEY (neg_id, spec_version, owner));
CREATE TABLE receipts (
    id INTEGER PRIMARY KEY AUTOINCREMENT, purpose TEXT NOT NULL, neg_id TEXT NOT NULL,
    round INTEGER, kind TEXT NOT NULL, ok INTEGER NOT NULL, package_sha256 TEXT NOT NULL,
    spec_source_sha256 TEXT NOT NULL, receipt TEXT NOT NULL, created_at TEXT NOT NULL);
CREATE INDEX receipts_digests ON receipts (package_sha256, spec_source_sha256);
CREATE TABLE packages (
    neg_id TEXT NOT NULL, round INTEGER NOT NULL, package TEXT NOT NULL, package_sha256 TEXT NOT NULL,
    library_sha256 TEXT, created_at TEXT NOT NULL, PRIMARY KEY (neg_id, round));
CREATE TABLE negotiations (
    neg_id TEXT PRIMARY KEY, exchange_id TEXT NOT NULL, role TEXT NOT NULL, updated_at TEXT NOT NULL);
CREATE TABLE reviews (
    review_id TEXT PRIMARY KEY, neg_id TEXT NOT NULL, review TEXT NOT NULL, updated_at TEXT NOT NULL);
CREATE TABLE audit (
    id INTEGER PRIMARY KEY AUTOINCREMENT, at TEXT NOT NULL, action TEXT NOT NULL, neg_id TEXT,
    allowed INTEGER NOT NULL, reasons TEXT NOT NULL, data TEXT NOT NULL);
CREATE TABLE cursors (exchange_id TEXT PRIMARY KEY, last_event_id INTEGER NOT NULL);
CREATE TABLE sessions (session_key TEXT PRIMARY KEY, session_id TEXT NOT NULL, updated_at TEXT NOT NULL)
"""]


class StoredSeal:
    """A sealed (or, for certified library entries, unsealable) spec version."""

    def __init__(self, row: Any):
        self.neg_id: str = row["neg_id"]
        self.spec_version: int = row["spec_version"]
        self.owner: str = row["owner"]
        self.source_sha256: str = row["source_sha256"]
        self.source = SpecSource.model_validate_json(row["spec_source"])
        self.seal = SealResult.model_validate_json(row["seal"]) if row["seal"] else None
        self.english: str = row["english"]
        self.posted = bool(row["posted"])

    @property
    def library(self) -> LibraryRef | None:
        return self.source.library


class GatewayStore:
    def __init__(self, path: str | Path, clock: Clock):
        self.db = Database(path, MIGRATIONS)
        self.clock = clock

    def _now(self) -> str:
        return self.clock.now().isoformat()

    # --- drafts ---------------------------------------------------------------------------------

    def create_draft(self, neg_id: str, provider: str, title: str, english: str) -> None:
        now = self._now()
        self.db.execute("INSERT INTO drafts (neg_id, provider, title, english, created_at, updated_at) "
                        "VALUES (?, ?, ?, ?, ?, ?)", (neg_id, provider, title, english, now, now))

    def draft(self, neg_id: str) -> dict[str, Any] | None:
        row = self.db.one("SELECT * FROM drafts WHERE neg_id = ?", (neg_id,))
        return dict(row) if row else None

    def drafts(self, status: str | None = None) -> list[dict[str, Any]]:
        sql, args = "SELECT * FROM drafts", ()
        if status:
            sql, args = sql + " WHERE status = ?", (status,)
        return [dict(r) for r in self.db.all(sql + " ORDER BY created_at", args)]

    def mark_posed(self, neg_id: str, exchange_id: str) -> None:
        self.db.execute("UPDATE drafts SET status = 'posed', exchange_id = ?, updated_at = ? WHERE neg_id = ?",
                        (exchange_id, self._now(), neg_id))

    # --- seals ----------------------------------------------------------------------------------

    def put_seal(self, neg_id: str, spec_version: int, owner: str, source: SpecSource, source_sha256: str,
                 seal: SealResult | None, english: str = "") -> None:
        self.db.execute(
            "INSERT OR REPLACE INTO seals (neg_id, spec_version, owner, source_sha256, spec_source, seal, "
            "english, posted, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, 0, ?)",
            (neg_id, spec_version, owner, source_sha256, source.model_dump_json(),
             seal.model_dump_json() if seal else None, english, self._now()))

    def seal(self, neg_id: str, spec_version: int, owner: str = "self") -> StoredSeal | None:
        row = self.db.one("SELECT * FROM seals WHERE neg_id = ? AND spec_version = ? AND owner = ?",
                          (neg_id, spec_version, owner))
        return StoredSeal(row) if row else None

    def mark_seal_posted(self, neg_id: str, spec_version: int) -> None:
        self.db.execute("UPDATE seals SET posted = 1 WHERE neg_id = ? AND spec_version = ? AND owner = 'self'",
                        (neg_id, spec_version))

    def latest_posted_version(self, neg_id: str) -> int | None:
        row = self.db.one("SELECT MAX(spec_version) AS v FROM seals WHERE neg_id = ? AND owner = 'self' AND posted = 1",
                          (neg_id,))
        return row["v"] if row else None

    # --- receipts -------------------------------------------------------------------------------

    def add_receipt(self, purpose: str, neg_id: str, round_: int | None, receipt: CheckReceipt) -> None:
        self.db.execute(
            "INSERT INTO receipts (purpose, neg_id, round, kind, ok, package_sha256, spec_source_sha256, "
            "receipt, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (purpose, neg_id, round_, receipt.kind, int(receipt.ok and receipt.request_satisfied),
             receipt.package_sha256, receipt.spec_source_sha256, receipt.model_dump_json(), self._now()))

    def receipts(self, purpose: str, package_sha256: str, spec_source_sha256: str | None = None
                 ) -> list[CheckReceipt]:
        sql = "SELECT receipt FROM receipts WHERE purpose = ? AND package_sha256 = ?"
        args: tuple[Any, ...] = (purpose, package_sha256)
        if spec_source_sha256 is not None:
            sql, args = sql + " AND spec_source_sha256 = ?", args + (spec_source_sha256,)
        return [CheckReceipt.model_validate_json(r["receipt"]) for r in self.db.all(sql + " ORDER BY id", args)]

    def receipts_for(self, neg_id: str, purpose: str | None = None) -> list[dict[str, Any]]:
        sql, args = "SELECT * FROM receipts WHERE neg_id = ?", (neg_id,)
        if purpose:
            sql, args = sql + " AND purpose = ?", (neg_id, purpose)
        return [dict(r) for r in self.db.all(sql + " ORDER BY id", args)]

    # --- provider package drafts ----------------------------------------------------------------

    def put_package(self, neg_id: str, round_: int, package: Package, package_sha256: str,
                    library_sha256: str | None = None) -> None:
        self.db.execute(
            "INSERT OR REPLACE INTO packages (neg_id, round, package, package_sha256, library_sha256, created_at)"
            " VALUES (?, ?, ?, ?, ?, ?)",
            (neg_id, round_, package.model_dump_json(), package_sha256, library_sha256, self._now()))

    def package(self, neg_id: str, round_: int) -> tuple[Package, str, str | None] | None:
        row = self.db.one("SELECT * FROM packages WHERE neg_id = ? AND round = ?", (neg_id, round_))
        if not row:
            return None
        return Package.model_validate_json(row["package"]), row["package_sha256"], row["library_sha256"]

    # --- negotiation directory, reviews ---------------------------------------------------------

    def remember(self, neg_id: str, exchange_id: str, role: str, authoritative: bool = False) -> None:
        """First sighting wins: neg_ids are client-chosen, so another exchange listing the same id must
        not reroute calls. Only the gateway that posed the negotiation records it authoritatively."""
        verb = "INSERT OR REPLACE" if authoritative else "INSERT OR IGNORE"
        self.db.execute(f"{verb} INTO negotiations (neg_id, exchange_id, role, updated_at) VALUES (?, ?, ?, ?)",
                        (neg_id, exchange_id, role, self._now()))

    def exchange_of(self, neg_id: str) -> str | None:
        row = self.db.one("SELECT exchange_id FROM negotiations WHERE neg_id = ?", (neg_id,))
        return row["exchange_id"] if row else None

    def cache_reviews(self, neg_id: str, reviews: list[Review]) -> None:
        for review in reviews:
            self.db.execute("INSERT OR REPLACE INTO reviews (review_id, neg_id, review, updated_at) "
                            "VALUES (?, ?, ?, ?)", (review.review_id, neg_id, review.model_dump_json(),
                                                    self._now()))

    def review_neg(self, review_id: str) -> str | None:
        row = self.db.one("SELECT neg_id FROM reviews WHERE review_id = ?", (review_id,))
        return row["neg_id"] if row else None

    # --- audit ----------------------------------------------------------------------------------

    def audit(self, action: str, neg_id: str | None, allowed: bool, reasons: list[str] | tuple[str, ...] = (),
              **data: Any) -> None:
        self.db.execute("INSERT INTO audit (at, action, neg_id, allowed, reasons, data) VALUES (?, ?, ?, ?, ?, ?)",
                        (self._now(), action, neg_id, int(allowed), json.dumps(list(reasons)),
                         json.dumps(data, default=str, sort_keys=True)))

    def audit_log(self, neg_id: str | None = None, limit: int = 200) -> list[dict[str, Any]]:
        sql, args = "SELECT * FROM audit", ()
        if neg_id:
            sql, args = sql + " WHERE neg_id = ?", (neg_id,)
        rows = self.db.all(sql + " ORDER BY id DESC LIMIT ?", (*args, limit))
        return [{**dict(r), "reasons": json.loads(r["reasons"]), "data": json.loads(r["data"])}
                for r in reversed(rows)]

    # --- cursors, sessions ----------------------------------------------------------------------

    def cursor(self, exchange_id: str) -> int:
        row = self.db.one("SELECT last_event_id FROM cursors WHERE exchange_id = ?", (exchange_id,))
        return row["last_event_id"] if row else 0

    def set_cursor(self, exchange_id: str, last_event_id: int) -> None:
        self.db.execute("INSERT OR REPLACE INTO cursors (exchange_id, last_event_id) VALUES (?, ?)",
                        (exchange_id, last_event_id))

    def session(self, key: str) -> str | None:
        row = self.db.one("SELECT session_id FROM sessions WHERE session_key = ?", (key,))
        return row["session_id"] if row else None

    def set_session(self, key: str, session_id: str) -> None:
        self.db.execute("INSERT OR REPLACE INTO sessions (session_key, session_id, updated_at) VALUES (?, ?, ?)",
                        (key, session_id, self._now()))

    def close(self) -> None:
        self.db.close()

