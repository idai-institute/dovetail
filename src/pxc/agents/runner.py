"""The agent runner: wakes the negotiator when something happens. No LLM runs in this loop.

For every configured exchange it long-polls `wait_events(after=cursor)` with the party's own bearer
token. Events caused by the agent itself are skipped; the rest are filtered by role (`WAKE_ON`)
and stored as *pending* together with the advanced cursor, in one transaction, in
`state/<agent>/runner.db`. Pending events are grouped by negotiation and handled by ONE backend turn
per negotiation, resuming the backend session stored for `<agent>:<neg_id>:negotiator`. A failed
turn is retried with exponential backoff (the events stay pending, also across restarts) and given
up after `max_attempts`. A failure of the model provider (a dropped stream, 429, 5xx: see
`upstream_failure`) is counted separately, waits longer and is given up after `max_upstream_attempts`,
so an outage of a gateway such as AxonHub does not use up the turn's own attempts. Turns never overlap: one runner per agent (file lock), one turn at a time.

Client kickoffs (`pxc agent ask`) are queued in the same database and run as a turn keyed by the
task id (`<agent>:t_<hex>:negotiator`). The gateway's `draft_spec` allocates the negotiation id, so
after the kickoff the runner finds the negotiation(s) it posted (`list_negotiations`) and stores the
kickoff session under `<agent>:<neg_id>:negotiator`: later events on that negotiation resume it.

Negotiator backend options read here: `wake_on` (list of event kinds), `max_attempts` (4),
`retry_backoff_s` (60), `max_upstream_attempts` (12), `upstream_backoff_s` (30, doubling),
`upstream_backoff_max_s` (900), `forward_env` (extra variable names for the gateway), `gateway_args`
(extra gateway flags, e.g. ["--fake-lean"]).
"""
from __future__ import annotations

import asyncio
import contextlib
import fcntl
import json
import logging
import os
import secrets
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any

from pxc.core.backend import AgentBackend, TurnRequest, TurnResult, upstream_failure
from pxc.core.clock import Clock, SystemClock
from pxc.core.config import AgentConfig, BackendConfig, ExchangeEndpoint
from pxc.core.db import Database
from mcp.client.stdio import StdioServerParameters

from pxc.core.mcp_client import McpClient
from pxc.gateway.__main__ import in_process_server
from pxc.core.models import Event, EventKind, check_agent_id

from . import prompts
from .backends import build_backend
from .common import AgentPaths, forward_env_names, gateway_env, gateway_spec, mine_target, token_env_names
from .workspace import prepare_workspace

log = logging.getLogger(__name__)

NEGOTIATOR = "negotiator"
WAKE_ON: dict[str, frozenset[str]] = {
    "client": frozenset({"proposed", "declined", "review_decided", "message", "expired",
                         "run_completed", "run_failed", "withdrawn", "closed"}),
    # `run_opened` is served by the gateway without a model turn when policy.serve_runs is "auto".
    "provider": frozenset({"posed", "countered", "message", "review_decided", "run_opened"}),
}

MIGRATIONS = [
    """
    CREATE TABLE cursors (exchange_id TEXT PRIMARY KEY, last_event_id INTEGER NOT NULL,
                          updated_at TEXT NOT NULL);
    CREATE TABLE sessions (session_key TEXT PRIMARY KEY, backend TEXT NOT NULL, session_id TEXT NOT NULL,
                           updated_at TEXT NOT NULL);
    CREATE TABLE pending (exchange_id TEXT NOT NULL, event_id INTEGER NOT NULL, neg_id TEXT NOT NULL,
                          kind TEXT NOT NULL, event TEXT NOT NULL, attempts INTEGER NOT NULL DEFAULT 0,
                          next_attempt_at TEXT NOT NULL, status TEXT NOT NULL DEFAULT 'pending',
                          last_error TEXT, PRIMARY KEY (exchange_id, event_id));
    CREATE INDEX pending_due ON pending (status, next_attempt_at);
    CREATE TABLE tasks (task_id TEXT PRIMARY KEY, exchange_id TEXT, provider TEXT NOT NULL,
                        task TEXT NOT NULL, title TEXT, respond_days REAL, status TEXT NOT NULL,
                        attempts INTEGER NOT NULL DEFAULT 0, next_attempt_at TEXT NOT NULL,
                        last_error TEXT, neg_ids TEXT, created_at TEXT NOT NULL);
    CREATE TABLE turns (turn_id INTEGER PRIMARY KEY AUTOINCREMENT, session_key TEXT NOT NULL,
                        exchange_id TEXT, neg_id TEXT, trigger TEXT NOT NULL, event_ids TEXT NOT NULL,
                        backend TEXT NOT NULL, resume_session_id TEXT, started_at TEXT NOT NULL,
                        finished_at TEXT, ok INTEGER, session_id TEXT, error TEXT,
                        transcript_path TEXT, final_text TEXT, usage TEXT)
    """,
    """
    ALTER TABLE pending ADD COLUMN upstream_attempts INTEGER NOT NULL DEFAULT 0;
    ALTER TABLE tasks ADD COLUMN upstream_attempts INTEGER NOT NULL DEFAULT 0
    """,
]


class RunnerBusy(RuntimeError):
    """Another runner (or kickoff) holds this agent's lock."""


@dataclass
class TurnRecord:
    turn_id: int
    session_key: str
    exchange_id: str | None
    neg_id: str | None
    trigger: str
    event_ids: list[int]
    ok: bool
    session_id: str | None
    resume_session_id: str | None
    error: str | None = None
    final_text: str = ""
    transcript_path: str | None = None
    usage: dict[str, Any] = field(default_factory=dict)


def session_key_for(agent_id: str, neg_id: str, role: str = NEGOTIATOR) -> str:
    return f"{agent_id}:{neg_id}:{role}"


def parse_event(data: dict[str, Any]) -> Event:
    """Tolerate fields a newer exchange might add."""
    return Event.model_validate({k: v for k, v in data.items() if k in Event.model_fields})


@contextlib.contextmanager
def runner_lock(path: Path) -> Iterator[None]:
    path.parent.mkdir(parents=True, exist_ok=True)
    handle = open(path, "a+")
    try:
        try:
            fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise RunnerBusy(f"another runner holds {path}") from error
        handle.seek(0)
        handle.truncate()
        handle.write(str(os.getpid()))
        handle.flush()
        yield
    finally:
        handle.close()


ExchangeClientFactory = Callable[[ExchangeEndpoint], McpClient]


class AgentRunner:
    def __init__(self, config: AgentConfig, config_path: str | Path,
                 backend_factory: Callable[[BackendConfig], AgentBackend] | None = None,
                 clock: Clock | None = None, *, skills_root: Path | None = None,
                 exchange_client: ExchangeClientFactory | None = None):
        if NEGOTIATOR not in config.backends:
            raise ValueError(f"agent {config.agent_id} has no [backends.{NEGOTIATOR}] configured")
        self.config = config
        self.config_path = Path(config_path).resolve()
        self.backend_factory = backend_factory or build_backend
        self.clock = clock or SystemClock()
        self.skills_root = skills_root
        self.exchange_client = exchange_client or self._default_exchange_client
        self.paths = AgentPaths(config.state_dir)
        self.db = Database(self.paths.runner_db, MIGRATIONS)
        options = config.backends[NEGOTIATOR].options
        self.wake_on = frozenset(options.get("wake_on", WAKE_ON[config.role]))
        self.max_attempts = int(options.get("max_attempts", 4))
        self.retry_backoff_s = float(options.get("retry_backoff_s", 60))
        self.max_upstream_attempts = int(options.get("max_upstream_attempts", 12))
        self.upstream_backoff_s = float(options.get("upstream_backoff_s", 30))
        self.upstream_backoff_max_s = float(options.get("upstream_backoff_max_s", 900))
        self._backends: dict[str, AgentBackend] = {}
        self._turn_lock = asyncio.Lock()

    # --- plumbing ---------------------------------------------------------------------------
    def _default_exchange_client(self, endpoint: ExchangeEndpoint) -> McpClient:
        token = os.environ.get(endpoint.token_env)
        if not token:
            raise RuntimeError(f"no token for exchange {endpoint.exchange_id}: set ${endpoint.token_env}")
        return McpClient(endpoint.url, token=token, timeout_s=self.config.poll_timeout_s + 30)

    def endpoint(self, exchange_id: str) -> ExchangeEndpoint:
        for endpoint in self.config.exchanges:
            if endpoint.exchange_id == exchange_id:
                return endpoint
        raise KeyError(f"exchange {exchange_id!r} is not configured for {self.config.agent_id}")

    def _now(self) -> datetime:
        return self.clock.now()

    def lock(self) -> contextlib.AbstractContextManager[None]:
        return runner_lock(self.paths.runner_lock)

    def cursor(self, exchange_id: str) -> int:
        row = self.db.one("SELECT last_event_id FROM cursors WHERE exchange_id = ?", (exchange_id,))
        return int(row["last_event_id"]) if row else 0

    def session(self, session_key: str, backend: str | None = None) -> str | None:
        row = self.db.one("SELECT backend, session_id FROM sessions WHERE session_key = ?", (session_key,))
        if row is None or (backend is not None and row["backend"] != backend):
            return None
        return str(row["session_id"])

    def _set_session(self, session_key: str, backend: str, session_id: str) -> None:
        self.db.execute(
            "INSERT INTO sessions (session_key, backend, session_id, updated_at) VALUES (?, ?, ?, ?) "
            "ON CONFLICT(session_key) DO UPDATE SET backend = excluded.backend, "
            "session_id = excluded.session_id, updated_at = excluded.updated_at",
            (session_key, backend, session_id, self._now().isoformat()))

    def _backend(self, config: BackendConfig) -> AgentBackend:
        if config.kind not in self._backends:
            self._backends[config.kind] = self.backend_factory(config)
        return self._backends[config.kind]

    def wants(self, event: Event) -> bool:
        return event.actor != self.config.agent_id and event.kind.value in self.wake_on

    # --- events -----------------------------------------------------------------------------
    async def poll(self, endpoint: ExchangeEndpoint, client: McpClient, timeout_s: float = 0) -> int:
        """One `wait_events` call; store wanted events as pending and advance the cursor atomically.
        Returns the number of newly pending events."""
        after = self.cursor(endpoint.exchange_id)
        reply = await client.call("wait_events", after=after, timeout_s=timeout_s, limit=100) or {}
        events = [parse_event(e) for e in reply.get("events", [])]
        last = max([after, int(reply.get("last_event_id") or 0), *(e.event_id for e in events)])
        now = self._now().isoformat()
        added = 0
        with self.db.transaction() as conn:
            for event in events:
                if not self.wants(event):
                    continue
                cur = conn.execute(
                    "INSERT OR IGNORE INTO pending (exchange_id, event_id, neg_id, kind, event, "
                    "next_attempt_at) VALUES (?, ?, ?, ?, ?, ?)",
                    (endpoint.exchange_id, event.event_id, event.neg_id, event.kind.value,
                     event.model_dump_json(), now))
                added += cur.rowcount
            conn.execute(
                "INSERT INTO cursors (exchange_id, last_event_id, updated_at) VALUES (?, ?, ?) "
                "ON CONFLICT(exchange_id) DO UPDATE SET last_event_id = excluded.last_event_id, "
                "updated_at = excluded.updated_at", (endpoint.exchange_id, last, now))
        return added

    def due_negotiations(self) -> list[tuple[str, str]]:
        rows = self.db.all(
            "SELECT exchange_id, neg_id, MIN(event_id) AS first FROM pending "
            "WHERE status = 'pending' AND next_attempt_at <= ? GROUP BY exchange_id, neg_id ORDER BY first",
            (self._now().isoformat(),))
        return [(r["exchange_id"], r["neg_id"]) for r in rows]

    def pending_events(self, exchange_id: str, neg_id: str, status: str = "pending") -> list[dict[str, Any]]:
        return [dict(r) for r in self.db.all(
            "SELECT * FROM pending WHERE exchange_id = ? AND neg_id = ? AND status = ? ORDER BY event_id",
            (exchange_id, neg_id, status))]

    async def fetch_negotiation(self, exchange_id: str, neg_id: str) -> dict[str, Any] | None:
        try:
            async with self.exchange_client(self.endpoint(exchange_id)) as client:
                return await client.call("get_negotiation", neg_id=neg_id)
        except Exception as error:
            log.warning("get_negotiation(%s) on %s failed: %s", neg_id, exchange_id, error)
            return None

    async def serve_runs(self, exchange_id: str, neg_id: str, rows: list[dict[str, Any]]) -> TurnRecord:
        """Provider with `serve_runs = "auto"`: answer `run_opened` events by calling the gateway's
        `serve_run` directly, so an active agreement's client is served without an LLM turn. The
        gateway still enforces the policy (client allowed, agreement active, executor trusted)."""
        spec = gateway_spec(self.config_path, env=gateway_env(self.config),
                            extra_args=self.config.backends[NEGOTIATOR].options.get("gateway_args", []))
        assert spec.command is not None
        params = in_process_server(spec) or \
            StdioServerParameters(command=spec.command, args=list(spec.args), env={**os.environ, **spec.env})
        ids = [int(r["event_id"]) for r in rows]
        numbers = [int(Event.model_validate_json(r["event"]).data["run"]) for r in rows]
        started = self._now().isoformat()
        lines, error = [], None
        try:
            async with McpClient(params) as gateway:
                for number in numbers:
                    served = await gateway.call("serve_run", neg_id=neg_id, run=number)
                    lines.append(f"served run {number}: submitted {served.get('submitted')}"
                                 + (f", missing {served['missing_inputs']}" if served.get("missing_inputs") else ""))
        except Exception as exc:  # noqa: BLE001 - retried like a failed turn
            error = f"{type(exc).__name__}: {exc}"
        ok = error is None
        turn_id = int(self.db.execute(
            "INSERT INTO turns (session_key, exchange_id, neg_id, trigger, event_ids, backend, started_at, "
            "finished_at, ok, error, final_text) VALUES (?, ?, ?, 'run_opened', ?, 'gateway', ?, ?, ?, ?, ?)",
            (f"{self.config.agent_id}:{neg_id}:serve", exchange_id, neg_id, json.dumps(ids), started,
             self._now().isoformat(), int(ok), error, "; ".join(lines))).lastrowid or 0)
        self._settle(exchange_id, ids, ok, error)
        return TurnRecord(turn_id=turn_id, session_key=f"{self.config.agent_id}:{neg_id}:serve",
                          exchange_id=exchange_id, neg_id=neg_id, trigger="run_opened", event_ids=ids, ok=ok,
                          session_id=None, resume_session_id=None, error=error, final_text="; ".join(lines))

    def _settle(self, exchange_id: str, ids: list[int], ok: bool, error: str | None) -> None:
        marks = ",".join("?" * len(ids))
        if ok:
            self.db.execute(f"DELETE FROM pending WHERE exchange_id = ? AND event_id IN ({marks})",
                            (exchange_id, *ids))
            return
        row = self.db.one(f"SELECT MAX(attempts) AS a, MAX(upstream_attempts) AS u FROM pending "
                          f"WHERE exchange_id = ? AND event_id IN ({marks})", (exchange_id, *ids))
        self._mark_failed(exchange_id, ids, int(row["a"] or 0), int(row["u"] or 0), error)

    def _retry(self, attempts: int, upstream: int, error: str | None, waiting: str) -> tuple[int, int, str, str]:
        """Counters, status and next attempt time after a failed turn. Upstream failures (the model
        provider) and turn failures have separate budgets and backoffs."""
        if upstream_failure(error):
            upstream += 1
            status = "failed" if upstream >= self.max_upstream_attempts else waiting
            delay = min(self.upstream_backoff_s * 2 ** (upstream - 1), self.upstream_backoff_max_s)
        else:
            attempts += 1
            status = "failed" if attempts >= self.max_attempts else waiting
            delay = self.retry_backoff_s * 2 ** (attempts - 1)
        return attempts, upstream, status, (self._now() + timedelta(seconds=delay)).isoformat()

    def _mark_failed(self, exchange_id: str, ids: list[int], attempts: int, upstream: int,
                     error: str | None) -> None:
        attempts, upstream, status, next_at = self._retry(attempts, upstream, error, "pending")
        marks = ",".join("?" * len(ids))
        self.db.execute(
            f"UPDATE pending SET attempts = ?, upstream_attempts = ?, status = ?, last_error = ?, "
            f"next_attempt_at = ? WHERE exchange_id = ? AND event_id IN ({marks})",
            (attempts, upstream, status, error, next_at, exchange_id, *ids))
        if status == "failed":
            log.error("giving up on events %s after %d attempts (%d upstream failures): %s",
                      ids, attempts, upstream, error)

    async def handle_negotiation(self, exchange_id: str, neg_id: str) -> TurnRecord | None:
        rows = self.pending_events(exchange_id, neg_id)
        if not rows:
            return None
        if self.config.role == "provider" and self.config.policy.serve_runs == "auto":
            runs = [r for r in rows if r["kind"] == EventKind.RUN_OPENED.value]
            if runs:
                return await self.serve_runs(exchange_id, neg_id, runs)
        events = [Event.model_validate_json(r["event"]) for r in rows]
        attempts = max(r["attempts"] for r in rows)
        upstream = max(r["upstream_attempts"] for r in rows)
        last_error = next((r["last_error"] for r in reversed(rows) if r["last_error"]), None)
        negotiation = await self.fetch_negotiation(exchange_id, neg_id)
        retry_note = (f"this is retry {attempts + upstream} of this wake-up; the previous attempt failed with: "
                      f"{last_error}. Check what was already done before repeating actions."
                      ) if attempts + upstream else None
        prompt = prompts.turn_prompt(agent_id=self.config.agent_id, role=self.config.role,
                                     exchange_id=exchange_id, neg_id=neg_id, now=self._now(),
                                     events=events, negotiation=negotiation, retry_note=retry_note)
        ids = [int(r["event_id"]) for r in rows]
        record = await self.run_turn(exchange_id=exchange_id, neg_id=neg_id, trigger=events[-1].kind.value,
                                     event_ids=ids, prompt=prompt,
                                     extra={"event_kinds": [e.kind.value for e in events],
                                            "negotiation_state": (negotiation or {}).get("state")})
        if record.ok:
            marks = ",".join("?" * len(ids))
            self.db.execute(f"DELETE FROM pending WHERE exchange_id = ? AND event_id IN ({marks})",
                            (exchange_id, *ids))
        else:
            self._mark_failed(exchange_id, ids, attempts, upstream, record.error)
        return record

    # --- kickoffs ---------------------------------------------------------------------------
    def queue_task(self, provider: str, task: str, *, exchange_id: str | None = None,
                   title: str | None = None, respond_days: float | None = None) -> str:
        """Queue a client kickoff; returns its task id. The gateway's `draft_spec` allocates the
        negotiation id during the turn, so the kickoff session is keyed by the task id and linked
        to the negotiation(s) it posted afterwards (`_link_kickoff`)."""
        if self.config.role != "client":
            raise ValueError("only clients pose problems")
        check_agent_id(provider)
        if exchange_id is not None:
            self.endpoint(exchange_id)
        task_id = "t_" + secrets.token_hex(6)
        now = self._now().isoformat()
        self.db.execute(
            "INSERT INTO tasks (task_id, exchange_id, provider, task, title, respond_days, status, "
            "next_attempt_at, created_at) VALUES (?, ?, ?, ?, ?, ?, 'queued', ?, ?)",
            (task_id, exchange_id, provider, task, title, respond_days, now, now))
        return task_id

    def task(self, task_id: str) -> dict[str, Any] | None:
        row = self.db.one("SELECT * FROM tasks WHERE task_id = ?", (task_id,))
        if row is None:
            return None
        out = dict(row)
        out["neg_ids"] = json.loads(out["neg_ids"] or "[]")
        return out

    def _linked_neg_ids(self) -> set[str]:
        linked: set[str] = set()
        for row in self.db.all("SELECT neg_ids FROM tasks WHERE neg_ids IS NOT NULL"):
            linked.update(json.loads(row["neg_ids"]))
        return linked

    async def _link_kickoff(self, provider: str, session_id: str | None) -> list[str]:
        """Find the negotiations this client opened with `provider` that no session or task knows yet,
        and resume the kickoff session for them."""
        already = self._linked_neg_ids()
        found: list[str] = []
        for endpoint in self.config.exchanges:
            try:
                async with self.exchange_client(endpoint) as client:
                    reply = await client.call("list_negotiations", role="client") or {}
            except Exception as error:
                log.warning("list_negotiations on %s failed: %s", endpoint.exchange_id, error)
                continue
            for row in reply.get("negotiations", []):
                neg_id = row.get("neg_id")
                if not neg_id or row.get("provider") != provider or row.get("client", self.config.agent_id) \
                        != self.config.agent_id or neg_id in already or neg_id in found \
                        or self.session(session_key_for(self.config.agent_id, neg_id)) is not None:
                    continue
                found.append(neg_id)
                if session_id:
                    self._set_session(session_key_for(self.config.agent_id, neg_id),
                                      self.config.backends[NEGOTIATOR].kind, session_id)
        return found

    async def run_kickoffs(self) -> list[TurnRecord]:
        rows = self.db.all("SELECT * FROM tasks WHERE status = 'queued' AND next_attempt_at <= ? "
                           "ORDER BY created_at", (self._now().isoformat(),))
        records = []
        for row in rows:
            task_id = row["task_id"]
            prompt = prompts.kickoff_prompt(agent_id=self.config.agent_id, provider=row["provider"],
                                            task=row["task"], exchange_id=row["exchange_id"], now=self._now(),
                                            respond_days=row["respond_days"], title=row["title"])
            record = await self.run_turn(
                exchange_id=row["exchange_id"], neg_id=None,
                session_key=session_key_for(self.config.agent_id, task_id), trigger="kickoff", event_ids=[],
                prompt=prompt, extra={"task_id": task_id, "task": row["task"], "provider": row["provider"],
                                      "title": row["title"] or "", "respond_days": row["respond_days"],
                                      "exchange": row["exchange_id"] or ""})
            records.append(record)
            neg_ids: list[str] = []
            if record.ok:
                neg_ids = await self._link_kickoff(row["provider"], record.session_id)
                attempts, upstream, status = row["attempts"] + 1, row["upstream_attempts"], \
                    "posed" if neg_ids else "unposed"
                next_at = self._now().isoformat()
            else:
                attempts, upstream, status, next_at = self._retry(row["attempts"], row["upstream_attempts"],
                                                                  record.error, "queued")
            self.db.execute("UPDATE tasks SET status = ?, attempts = ?, upstream_attempts = ?, last_error = ?, "
                            "next_attempt_at = ?, neg_ids = ? WHERE task_id = ?",
                            (status, attempts, upstream, record.error, next_at, json.dumps(neg_ids), task_id))
        return records

    # --- one backend turn -------------------------------------------------------------------
    async def run_turn(self, *, exchange_id: str | None, neg_id: str | None, trigger: str,
                       event_ids: list[int], prompt: str, session_key: str | None = None,
                       extra: dict[str, Any] | None = None) -> TurnRecord:
        if session_key is None:
            assert neg_id is not None
            session_key = session_key_for(self.config.agent_id, neg_id)
        async with self._turn_lock:
            backend_config = self.config.backends[NEGOTIATOR]
            backend = self._backend(backend_config)
            workspace = prepare_workspace(self.config, self.skills_root)
            resume = self.session(session_key, backend_config.kind)
            target = mine_target(self.config)
            request = TurnRequest(
                role=NEGOTIATOR, session_key=session_key, prompt=prompt, workspace=workspace,
                mcp_servers=[gateway_spec(self.config_path, env=gateway_env(self.config),
                                          extra_args=backend_config.options.get("gateway_args", []))],
                skills_dir=workspace / ".agents" / "skills",
                resume_session_id=resume, model=backend_config.model, timeout_s=backend_config.timeout_s,
                extra={
                    "config_path": str(self.config_path), "config_dir": str(self.config_path.parent),
                    "agent_id": self.config.agent_id, "party_role": self.config.role,
                    "state_dir": str(self.config.state_dir), "exchange_id": exchange_id, "neg_id": neg_id,
                    "event_kind": trigger, "event_ids": event_ids,
                    "writable_dirs": [str(target.resolve())] if target.is_dir() else [],
                    "forward_env": forward_env_names(self.config, backend_config.options.get("forward_env", [])),
                    "secret_env": token_env_names(self.config),
                    "system_prompt": prompts.system_prompt(self.config.role, self.config.agent_id),
                    **(extra or {}),
                })
            started = self._now().isoformat()
            turn_id = int(self.db.execute(
                "INSERT INTO turns (session_key, exchange_id, neg_id, trigger, event_ids, backend, "
                "resume_session_id, started_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                (session_key, exchange_id, neg_id, trigger, json.dumps(event_ids), backend_config.kind,
                 resume, started)).lastrowid or 0)
            try:
                result = await backend.run_turn(request)
            except asyncio.CancelledError:
                self.db.execute("UPDATE turns SET finished_at = ?, ok = 0, error = 'cancelled' WHERE turn_id = ?",
                                (self._now().isoformat(), turn_id))
                raise
            except Exception as error:  # a backend bug must not kill the runner
                log.exception("backend %s failed", backend_config.kind)
                result = TurnResult(ok=False, session_id=None, final_text="",
                                    error=f"{type(error).__name__}: {error}")
            if result.session_id:
                self._set_session(session_key, backend_config.kind, result.session_id)
            self.db.execute(
                "UPDATE turns SET finished_at = ?, ok = ?, session_id = ?, error = ?, transcript_path = ?, "
                "final_text = ?, usage = ? WHERE turn_id = ?",
                (self._now().isoformat(), int(result.ok), result.session_id, result.error,
                 result.transcript_path, result.final_text, json.dumps(result.usage, default=str), turn_id))
            return TurnRecord(turn_id=turn_id, session_key=session_key, exchange_id=exchange_id, neg_id=neg_id,
                              trigger=trigger, event_ids=event_ids, ok=result.ok, session_id=result.session_id,
                              resume_session_id=resume, error=result.error, final_text=result.final_text,
                              transcript_path=result.transcript_path, usage=result.usage)

    # --- loops ------------------------------------------------------------------------------
    async def run_due(self) -> list[TurnRecord]:
        records = []
        for exchange_id, neg_id in self.due_negotiations():
            record = await self.handle_negotiation(exchange_id, neg_id)
            if record is not None:
                records.append(record)
        return records

    async def run_once(self, timeout_s: float = 0) -> list[TurnRecord]:
        """Poll every exchange once, then run queued kickoffs and every due negotiation turn."""
        for endpoint in self.config.exchanges:
            try:
                async with self.exchange_client(endpoint) as client:
                    await self.poll(endpoint, client, timeout_s)
            except Exception as error:
                log.warning("polling %s failed: %s", endpoint.exchange_id, error)
        return [*(await self.run_kickoffs()), *(await self.run_due())]

    def _seconds_until_next_due(self, cap: float = 60.0) -> float:
        row = self.db.one("SELECT MIN(t) AS t FROM (SELECT MIN(next_attempt_at) AS t FROM pending "
                          "WHERE status = 'pending' UNION ALL SELECT MIN(next_attempt_at) FROM tasks "
                          "WHERE status = 'queued')")
        if row is None or row["t"] is None:
            return cap
        delta = (datetime.fromisoformat(row["t"]) - self._now()).total_seconds()
        return max(0.0, min(cap, delta))

    async def _poll_loop(self, endpoint: ExchangeEndpoint, wake: asyncio.Event, stop: asyncio.Event) -> None:
        loop = asyncio.get_running_loop()
        delay = 1.0
        while not stop.is_set():
            try:
                async with self.exchange_client(endpoint) as client:
                    delay = 1.0
                    while not stop.is_set():
                        started = loop.time()
                        if await self.poll(endpoint, client, self.config.poll_timeout_s):
                            wake.set()
                        elif loop.time() - started < 1.0:
                            await asyncio.sleep(1.0)  # the exchange did not long-poll: don't spin
            except asyncio.CancelledError:
                raise
            except Exception as error:
                log.warning("event stream %s: %s; reconnecting in %.0fs", endpoint.exchange_id, error, delay)
                await asyncio.sleep(delay)
                delay = min(delay * 2, 60.0)

    async def serve(self, stop: asyncio.Event | None = None) -> None:
        """`run_forever` while holding this agent's runner lock (for hosts embedding the runner)."""
        with self.lock():
            await self.run_forever(stop)

    async def run_forever(self, stop: asyncio.Event | None = None) -> None:
        """Poll every exchange concurrently and run turns until `stop` is set. The caller holds
        `lock()` (the CLI does; `serve()` does it for you)."""
        stop = stop or asyncio.Event()
        wake = asyncio.Event()
        prepare_workspace(self.config, self.skills_root)
        pollers = [asyncio.create_task(self._poll_loop(e, wake, stop)) for e in self.config.exchanges]
        try:
            while not stop.is_set():
                wake.clear()
                for record in [*(await self.run_kickoffs()), *(await self.run_due())]:
                    log.info("turn %s %s %s: %s", record.turn_id, record.neg_id, record.trigger,
                             "ok" if record.ok else f"failed ({record.error})")
                waiters = [asyncio.create_task(wake.wait()), asyncio.create_task(stop.wait())]
                try:
                    await asyncio.wait(waiters, timeout=self._seconds_until_next_due(),
                                       return_when=asyncio.FIRST_COMPLETED)
                finally:
                    for waiter in waiters:
                        waiter.cancel()
        finally:
            for poller in pollers:
                poller.cancel()
            await asyncio.gather(*pollers, return_exceptions=True)
