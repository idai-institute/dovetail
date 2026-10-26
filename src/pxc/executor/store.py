"""Durable executor state (SQLite through `core.db.Database`).

One run per `(exchange_url, neg_id)`. A run keeps the agreement snapshot and the exact package the
executor verified, the private inputs, the outputs and the reports it sent to the exchange.

Privacy: inputs are stored in plain JSON in this database, which only the executor operator can
read. No tool ever returns an input payload (callers only learn which slots were received), and the
entrypoint's raw stdout/stderr are kept for the operator only. Outputs leave only through
`get_output`, filtered by the caller's role. Protect the database file accordingly.
"""
from __future__ import annotations

import json
from datetime import datetime
from typing import Any, Literal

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
]


class Run(BaseModel):
    exchange_url: str
    neg_id: str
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
    error: str | None = None
    reported_status: str | None = None
    opened_by: str
    opened_at: datetime
    started_at: datetime | None = None
    finished_at: datetime | None = None
    updated_at: datetime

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
        exchange_url=row["exchange_url"], neg_id=row["neg_id"], exchange_id=row["exchange_id"],
        client=row["client"], provider=row["provider"], round=row["round"],
        agreement=Agreement.model_validate_json(row["agreement_json"]),
        package=Package.model_validate_json(row["package_json"]),
        package_sha256=row["package_sha256"], materialized=bool(row["materialized"]),
        status=row["status"],
        outputs=json.loads(row["outputs_json"]) if row["outputs_json"] is not None else None,
        output_sha256=row["output_sha256"], error=row["error"],
        reported_status=row["reported_status"], opened_by=row["opened_by"],
        opened_at=datetime.fromisoformat(row["opened_at"]), started_at=dt("started_at"),
        finished_at=dt("finished_at"), updated_at=datetime.fromisoformat(row["updated_at"]))


class RunStore:
    def __init__(self, db: Database):
        self.db = db
        db.migrate(MIGRATIONS)

    # --- runs -----------------------------------------------------------------------------------

    def create(self, *, exchange_url: str, agreement: Agreement, package: Package,
               package_sha256: str, opened_by: str, at: datetime) -> Run:
        self.db.execute(
            """INSERT INTO runs (exchange_url, neg_id, exchange_id, client, provider, round,
                   agreement_json, package_json, package_sha256, materialized, status, opened_by,
                   opened_at, updated_at)
               VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 0, 'opened', ?, ?, ?)""",
            (exchange_url, agreement.neg_id, agreement.exchange_id, agreement.client,
             agreement.provider, agreement.round, agreement.model_dump_json(),
             package.model_dump_json(), package_sha256, opened_by, _ts(at), _ts(at)))
        run = self.get(exchange_url, agreement.neg_id)
        assert run is not None
        return run

    def get(self, exchange_url: str, neg_id: str) -> Run | None:
        row = self.db.one("SELECT * FROM runs WHERE exchange_url = ? AND neg_id = ?", (exchange_url, neg_id))
        return _row_to_run(row) if row else None

    def find(self, neg_id: str) -> list[Run]:
        rows = self.db.all("SELECT * FROM runs WHERE neg_id = ? ORDER BY exchange_url", (neg_id,))
        return [_row_to_run(row) for row in rows]

    def by_status(self, *statuses: RunStatus) -> list[Run]:
        marks = ",".join("?" * len(statuses))
        rows = self.db.all(f"SELECT * FROM runs WHERE status IN ({marks}) ORDER BY opened_at", statuses)
        return [_row_to_run(row) for row in rows]

    def set_materialized(self, exchange_url: str, neg_id: str, at: datetime) -> None:
        self.db.execute("UPDATE runs SET materialized = 1, updated_at = ? WHERE exchange_url = ? AND neg_id = ?",
                        (_ts(at), exchange_url, neg_id))

    def start(self, exchange_url: str, neg_id: str, at: datetime) -> bool:
        """`opened` -> `running` if every input slot is present. Returns True if it started."""
        with self.db.transaction() as conn:
            return self._start_if_complete(conn, exchange_url, neg_id, at)

    def _start_if_complete(self, conn: Any, exchange_url: str, neg_id: str, at: datetime) -> bool:
        row = conn.execute("SELECT status, package_json FROM runs WHERE exchange_url = ? AND neg_id = ?",
                           (exchange_url, neg_id)).fetchone()
        if row is None or row["status"] != "opened":
            return False
        package = Package.model_validate_json(row["package_json"])
        required = set(package.io.inputs) if package.io else set()
        have = {r["slot"] for r in conn.execute(
            "SELECT slot FROM run_inputs WHERE exchange_url = ? AND neg_id = ?", (exchange_url, neg_id))}
        if not required <= have:
            return False
        conn.execute("""UPDATE runs SET status = 'running', started_at = ?, updated_at = ?
                        WHERE exchange_url = ? AND neg_id = ?""", (_ts(at), _ts(at), exchange_url, neg_id))
        return True

    def finish(self, exchange_url: str, neg_id: str, *, status: Literal["completed", "failed"], at: datetime,
               outputs: dict[str, Any] | None = None, output_sha256: str | None = None,
               error: str | None = None, stdout: str | None = None, stderr: str | None = None) -> None:
        self.db.execute(
            """UPDATE runs SET status = ?, outputs_json = ?, output_sha256 = ?, error = ?,
                   stdout = COALESCE(?, stdout), stderr = COALESCE(?, stderr),
                   finished_at = ?, updated_at = ?
               WHERE exchange_url = ? AND neg_id = ?""",
            (status, json.dumps(outputs) if outputs is not None else None, output_sha256, error,
             stdout, stderr, _ts(at), _ts(at), exchange_url, neg_id))

    def operator_logs(self, exchange_url: str, neg_id: str) -> dict[str, str | None]:
        """Raw entrypoint stdout/stderr. Operator use only; never returned by a tool."""
        row = self.db.one("SELECT stdout, stderr FROM runs WHERE exchange_url = ? AND neg_id = ?",
                          (exchange_url, neg_id))
        return {"stdout": row["stdout"], "stderr": row["stderr"]} if row else {}

    # --- inputs ---------------------------------------------------------------------------------

    def submit_input(self, exchange_url: str, neg_id: str, slot: str, payload: Any, *,
                     by: str, at: datetime) -> tuple[bool, bool]:
        """Store (or, before the run starts, replace) one input. Atomically starts the run once
        every slot is present. Returns (replaced, started); raises InputClosed after the start."""
        with self.db.transaction() as conn:
            row = conn.execute("SELECT status FROM runs WHERE exchange_url = ? AND neg_id = ?",
                               (exchange_url, neg_id)).fetchone()
            if row is None:
                raise KeyError((exchange_url, neg_id))
            if row["status"] != "opened":
                raise InputClosed(row["status"])
            replaced = conn.execute(
                "SELECT 1 FROM run_inputs WHERE exchange_url = ? AND neg_id = ? AND slot = ?",
                (exchange_url, neg_id, slot)).fetchone() is not None
            conn.execute(
                """INSERT OR REPLACE INTO run_inputs
                       (exchange_url, neg_id, slot, payload_json, submitted_by, submitted_at)
                   VALUES (?, ?, ?, ?, ?, ?)""",
                (exchange_url, neg_id, slot, json.dumps(payload, ensure_ascii=False), by, _ts(at)))
            conn.execute("UPDATE runs SET updated_at = ? WHERE exchange_url = ? AND neg_id = ?",
                         (_ts(at), exchange_url, neg_id))
            started = self._start_if_complete(conn, exchange_url, neg_id, at)
            return replaced, started

    def received(self, exchange_url: str, neg_id: str) -> list[str]:
        rows = self.db.all("SELECT slot FROM run_inputs WHERE exchange_url = ? AND neg_id = ? ORDER BY slot",
                           (exchange_url, neg_id))
        return [row["slot"] for row in rows]

    def inputs(self, exchange_url: str, neg_id: str) -> dict[str, Any]:
        """The private payloads, for building the entrypoint's stdin only."""
        rows = self.db.all("SELECT slot, payload_json FROM run_inputs WHERE exchange_url = ? AND neg_id = ?",
                           (exchange_url, neg_id))
        return {row["slot"]: json.loads(row["payload_json"]) for row in rows}

    # --- reports to the exchange ----------------------------------------------------------------

    def record_report(self, exchange_url: str, neg_id: str, status: str, *, ok: bool,
                      error: str | None, at: datetime) -> None:
        with self.db.transaction() as conn:
            conn.execute("""INSERT INTO run_reports (exchange_url, neg_id, status, ok, error, at)
                            VALUES (?, ?, ?, ?, ?, ?)""", (exchange_url, neg_id, status, int(ok), error, _ts(at)))
            if ok:
                conn.execute("UPDATE runs SET reported_status = ? WHERE exchange_url = ? AND neg_id = ?",
                             (status, exchange_url, neg_id))

    def reports(self, exchange_url: str, neg_id: str) -> list[dict[str, Any]]:
        rows = self.db.all("""SELECT status, ok, error, at FROM run_reports
                              WHERE exchange_url = ? AND neg_id = ? ORDER BY report_id""", (exchange_url, neg_id))
        return [{"status": r["status"], "ok": bool(r["ok"]), "error": r["error"], "at": r["at"]} for r in rows]
