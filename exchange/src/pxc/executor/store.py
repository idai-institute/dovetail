"""Durable executor state (SQLite through `core.db.Database`).

Runs are keyed `(exchange_url, neg_id, run)`: an accepted agreement is a standing session, and the
client may start run 1, 2, ... as its terms allow. Each run keeps the agreement snapshot and the exact
package the executor verified, the private inputs, the outputs and the reports it sent to the exchange.

Privacy: inputs are stored in plain JSON in this database, which only the executor operator can
read. No tool ever returns an input payload (callers only learn which slots were received), and the
entrypoint's raw stdout/stderr are kept for the operator only. Outputs leave only through
`get_output`, filtered by the caller's role. Protect the database file accordingly.
"""
from __future__ import annotations

import json
from datetime import datetime
from typing import Any, Literal, NamedTuple

from pydantic import BaseModel

from pxc.core.db import Database
from pxc.core.models import Agreement, Package

RunStatus = Literal["opened", "running", "completed", "failed"]

MIGRATIONS = [
    """
    CREATE TABLE runs (
        exchange_url TEXT NOT NULL,
        neg_id TEXT NOT NULL,
        exchange_id TEXT NOT NULL,
        client TEXT NOT NULL,
        provider TEXT NOT NULL,
        round INTEGER NOT NULL,
        agreement_json TEXT NOT NULL,
        package_json TEXT NOT NULL,
        package_sha256 TEXT NOT NULL,
        materialized INTEGER NOT NULL DEFAULT 0,
        status TEXT NOT NULL,
        outputs_json TEXT,
        output_sha256 TEXT,
        error TEXT,
        stdout TEXT,
        stderr TEXT,
        reported_status TEXT,
        opened_by TEXT NOT NULL,
        opened_at TEXT NOT NULL,
        started_at TEXT,
        finished_at TEXT,
        updated_at TEXT NOT NULL,
        PRIMARY KEY (exchange_url, neg_id)
    );
    CREATE INDEX runs_neg ON runs(neg_id);
    CREATE TABLE run_inputs (
        exchange_url TEXT NOT NULL,
        neg_id TEXT NOT NULL,
        slot TEXT NOT NULL,
        payload_json TEXT NOT NULL,
        submitted_by TEXT NOT NULL,
        submitted_at TEXT NOT NULL,
        PRIMARY KEY (exchange_url, neg_id, slot),
        FOREIGN KEY (exchange_url, neg_id) REFERENCES runs(exchange_url, neg_id) ON DELETE CASCADE
    );
    CREATE TABLE run_reports (
        report_id INTEGER PRIMARY KEY AUTOINCREMENT,
        exchange_url TEXT NOT NULL,
        neg_id TEXT NOT NULL,
        status TEXT NOT NULL,
        ok INTEGER NOT NULL,
        error TEXT,
        at TEXT NOT NULL
    )
    """,
    # keep: Standing agreements: several numbered runs per negotiation. Executor state is per deployment
    # and holds no history worth keeping across this change, so the tables are recreated.
    """
    DROP TABLE run_reports;
    DROP TABLE run_inputs;
    DROP TABLE runs;
    CREATE TABLE runs (
        exchange_url TEXT NOT NULL, neg_id TEXT NOT NULL, run INTEGER NOT NULL, exchange_id TEXT NOT NULL,
        client TEXT NOT NULL, provider TEXT NOT NULL, round INTEGER NOT NULL, agreement_json TEXT NOT NULL,
        package_json TEXT NOT NULL, package_sha256 TEXT NOT NULL, materialized INTEGER NOT NULL DEFAULT 0,
        status TEXT NOT NULL, outputs_json TEXT, output_sha256 TEXT, error TEXT, stdout TEXT, stderr TEXT,
        reported_status TEXT, opened_by TEXT NOT NULL, opened_at TEXT NOT NULL, started_at TEXT,
        finished_at TEXT, updated_at TEXT NOT NULL,
        PRIMARY KEY (exchange_url, neg_id, run)
    );
    CREATE INDEX runs_neg ON runs(neg_id);
    CREATE TABLE run_inputs (
        exchange_url TEXT NOT NULL, neg_id TEXT NOT NULL, run INTEGER NOT NULL, slot TEXT NOT NULL,
        payload_json TEXT NOT NULL, submitted_by TEXT NOT NULL, submitted_at TEXT NOT NULL,
        PRIMARY KEY (exchange_url, neg_id, run, slot),
        FOREIGN KEY (exchange_url, neg_id, run) REFERENCES runs(exchange_url, neg_id, run) ON DELETE CASCADE
    );
    CREATE TABLE run_reports (
        report_id INTEGER PRIMARY KEY AUTOINCREMENT, exchange_url TEXT NOT NULL, neg_id TEXT NOT NULL,
        run INTEGER NOT NULL, status TEXT NOT NULL, ok INTEGER NOT NULL, error TEXT, at TEXT NOT NULL
    )
    """,
    "ALTER TABLE runs ADD COLUMN executable_sha256 TEXT",
]


class RunKey(NamedTuple):
    """Identifies one run: the exchange, the agreement (negotiation) and the run number."""
    exchange_url: str
    neg_id: str
    run: int


KEY = "exchange_url = ? AND neg_id = ? AND run = ?"


class Run(BaseModel):
    exchange_url: str
    neg_id: str
    run: int
    exchange_id: str
    client: str
    provider: str
    round: int
    agreement: Agreement
    package: Package
    package_sha256: str
    materialized: bool
    status: RunStatus
    outputs: dict[str, Any] | None = None
    output_sha256: str | None = None
    executable_sha256: str | None = None
    error: str | None = None
    reported_status: str | None = None
    opened_by: str
    opened_at: datetime
    started_at: datetime | None = None
    finished_at: datetime | None = None
    updated_at: datetime

    @property
    def key(self) -> RunKey:
        return RunKey(self.exchange_url, self.neg_id, self.run)

    def roles(self, agent: str) -> set[str]:
        return ({"client"} if agent == self.client else set()) | ({"provider"} if agent == self.provider else set())

    @property
    def inputs_spec(self) -> dict[str, str]:
        return dict(self.package.io.inputs) if self.package.io else {}

    @property
    def outputs_spec(self) -> dict[str, str]:
        return dict(self.package.io.outputs) if self.package.io else {}


class InputClosed(Exception):
    """Inputs are accepted only while the run is `opened`."""

    def __init__(self, status: str):
        super().__init__(status)
        self.status = status


def _ts(value: datetime | None) -> str | None:
    return value.isoformat() if value else None


def _row_to_run(row: Any) -> Run:
    def dt(key: str) -> datetime | None:
        return datetime.fromisoformat(row[key]) if row[key] else None

    return Run(
        exchange_url=row["exchange_url"], neg_id=row["neg_id"], run=row["run"], exchange_id=row["exchange_id"],
        client=row["client"], provider=row["provider"], round=row["round"],
        agreement=Agreement.model_validate_json(row["agreement_json"]),
        package=Package.model_validate_json(row["package_json"]),
        package_sha256=row["package_sha256"], materialized=bool(row["materialized"]),
        status=row["status"],
        outputs=json.loads(row["outputs_json"]) if row["outputs_json"] is not None else None,
        output_sha256=row["output_sha256"], executable_sha256=row["executable_sha256"], error=row["error"],
        reported_status=row["reported_status"], opened_by=row["opened_by"],
        opened_at=datetime.fromisoformat(row["opened_at"]), started_at=dt("started_at"),
        finished_at=dt("finished_at"), updated_at=datetime.fromisoformat(row["updated_at"]))


class RunStore:
    def __init__(self, db: Database):
        self.db = db
        db.migrate(MIGRATIONS)

    def create(self, key: RunKey, *, agreement: Agreement, package: Package, package_sha256: str,
               opened_by: str, at: datetime) -> Run:
        self.db.execute(
            """INSERT INTO runs (exchange_url, neg_id, run, exchange_id, client, provider, round,
                   agreement_json, package_json, package_sha256, materialized, status, opened_by,
                   opened_at, updated_at)
               VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, 'opened', ?, ?, ?)""",
            (*key, agreement.exchange_id, agreement.client, agreement.provider, agreement.round,
             agreement.model_dump_json(), package.model_dump_json(), package_sha256, opened_by, _ts(at), _ts(at)))
        found = self.get(key)
        assert found is not None
        return found

    def get(self, key: RunKey) -> Run | None:
        row = self.db.one(f"SELECT * FROM runs WHERE {KEY}", key)
        return _row_to_run(row) if row else None

    def find(self, neg_id: str, run: int | None = None) -> list[Run]:
        """Runs of `neg_id` on any exchange; with `run=None`, only the latest run per exchange."""
        if run is not None:
            rows = self.db.all("SELECT * FROM runs WHERE neg_id = ? AND run = ? ORDER BY exchange_url",
                               (neg_id, run))
        else:
            rows = self.db.all(
                "SELECT r.* FROM runs r JOIN (SELECT exchange_url, MAX(run) AS last FROM runs "
                "WHERE neg_id = ? GROUP BY exchange_url) m ON m.exchange_url = r.exchange_url "
                "AND m.last = r.run WHERE r.neg_id = ? ORDER BY r.exchange_url", (neg_id, neg_id))
        return [_row_to_run(row) for row in rows]

    def all_runs(self, exchange_url: str, neg_id: str) -> list[Run]:
        rows = self.db.all("SELECT * FROM runs WHERE exchange_url = ? AND neg_id = ? ORDER BY run",
                           (exchange_url, neg_id))
        return [_row_to_run(row) for row in rows]

    def by_status(self, *statuses: RunStatus) -> list[Run]:
        marks = ",".join("?" * len(statuses))
        rows = self.db.all(f"SELECT * FROM runs WHERE status IN ({marks}) ORDER BY opened_at", statuses)
        return [_row_to_run(row) for row in rows]

    def set_materialized(self, key: RunKey, at: datetime) -> None:
        self.db.execute(f"UPDATE runs SET materialized = 1, updated_at = ? WHERE {KEY}", (_ts(at), *key))

    def start(self, key: RunKey, at: datetime) -> bool:
        """`opened` -> `running` if every input slot is present. Returns True if it started."""
        with self.db.transaction() as conn:
            return self._start_if_complete(conn, key, at)

    def _start_if_complete(self, conn: Any, key: RunKey, at: datetime) -> bool:
        row = conn.execute(f"SELECT status, package_json FROM runs WHERE {KEY}", key).fetchone()
        if row is None or row["status"] != "opened":
            return False
        package = Package.model_validate_json(row["package_json"])
        required = set(package.io.inputs) if package.io else set()
        have = {r["slot"] for r in conn.execute(f"SELECT slot FROM run_inputs WHERE {KEY}", key)}
        if not required <= have:
            return False
        conn.execute(f"UPDATE runs SET status = 'running', started_at = ?, updated_at = ? WHERE {KEY}",
                     (_ts(at), _ts(at), *key))
        return True

    def set_executable(self, key: RunKey, sha256: str) -> None:
        """The digest of the audited binary that serves this run."""
        self.db.execute(f"UPDATE runs SET executable_sha256 = ? WHERE {KEY}", (sha256, *key))

    def finish(self, key: RunKey, *, status: Literal["completed", "failed"], at: datetime,
               outputs: dict[str, Any] | None = None, output_sha256: str | None = None,
               error: str | None = None, stdout: str | None = None, stderr: str | None = None) -> None:
        self.db.execute(
            f"""UPDATE runs SET status = ?, outputs_json = ?, output_sha256 = ?, error = ?,
                   stdout = COALESCE(?, stdout), stderr = COALESCE(?, stderr),
                   finished_at = ?, updated_at = ?
               WHERE {KEY}""",
            (status, json.dumps(outputs) if outputs is not None else None, output_sha256, error,
             stdout, stderr, _ts(at), _ts(at), *key))

    def operator_logs(self, key: RunKey) -> dict[str, str | None]:
        """Raw entrypoint stdout/stderr. Operator use only; never returned by a tool."""
        row = self.db.one(f"SELECT stdout, stderr FROM runs WHERE {KEY}", key)
        return {"stdout": row["stdout"], "stderr": row["stderr"]} if row else {}

    def submit_input(self, key: RunKey, slot: str, payload: Any, *, by: str, at: datetime) -> tuple[bool, bool]:
        """Store (or, before the run starts, replace) one input. Atomically starts the run once
        every slot is present. Returns (replaced, started); raises InputClosed after the start."""
        with self.db.transaction() as conn:
            row = conn.execute(f"SELECT status FROM runs WHERE {KEY}", key).fetchone()
            if row is None:
                raise KeyError(key)
            if row["status"] != "opened":
                raise InputClosed(row["status"])
            replaced = conn.execute(f"SELECT 1 FROM run_inputs WHERE {KEY} AND slot = ?",
                                    (*key, slot)).fetchone() is not None
            conn.execute(
                """INSERT OR REPLACE INTO run_inputs
                       (exchange_url, neg_id, run, slot, payload_json, submitted_by, submitted_at)
                   VALUES (?, ?, ?, ?, ?, ?, ?)""",
                (*key, slot, json.dumps(payload, ensure_ascii=False), by, _ts(at)))
            conn.execute(f"UPDATE runs SET updated_at = ? WHERE {KEY}", (_ts(at), *key))
            return replaced, self._start_if_complete(conn, key, at)

    def received(self, key: RunKey) -> list[str]:
        return [row["slot"] for row in self.db.all(f"SELECT slot FROM run_inputs WHERE {KEY} ORDER BY slot", key)]

    def inputs(self, key: RunKey) -> dict[str, Any]:
        """The private payloads, for building the entrypoint's stdin only."""
        rows = self.db.all(f"SELECT slot, payload_json FROM run_inputs WHERE {KEY}", key)
        return {row["slot"]: json.loads(row["payload_json"]) for row in rows}

    def record_report(self, key: RunKey, status: str, *, ok: bool, error: str | None, at: datetime) -> None:
        with self.db.transaction() as conn:
            conn.execute("""INSERT INTO run_reports (exchange_url, neg_id, run, status, ok, error, at)
                            VALUES (?, ?, ?, ?, ?, ?, ?)""", (*key, status, int(ok), error, _ts(at)))
            if ok:
                conn.execute(f"UPDATE runs SET reported_status = ? WHERE {KEY}", (status, *key))

    def reports(self, key: RunKey) -> list[dict[str, Any]]:
        rows = self.db.all(f"SELECT status, ok, error, at FROM run_reports WHERE {KEY} ORDER BY report_id", key)
        return [{"status": r["status"], "ok": bool(r["ok"]), "error": r["error"], "at": r["at"]} for r in rows]
