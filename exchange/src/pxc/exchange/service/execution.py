"""Runs of an agreement: the executor opens each run for the client and reports its status."""
from __future__ import annotations

from datetime import datetime

from pxc.core.models import EventKind, RunRecord, State

from ..states import RUN_EVENTS, RUN_FROM, Role
from .base import Conflict, ExchangeError, Forbidden, NotFound
from .events import EventsMixin, _mutation


class ExecutionMixin(EventsMixin):

    def _executor_row(self, agent: str, neg_id: str) -> dict:
        row, role = self._party(agent, neg_id, executor_ok=True)
        if role is not Role.EXECUTOR or agent != row["executor_id"]:
            raise Forbidden(f"{neg_id}: only the agreement's executor may open or report runs")
        return row

    @_mutation
    def open_run(self, now: datetime, agent: str, neg_id: str, requested_by: str) -> RunRecord:
        """Executor: record a new run the client asked for. Refused unless the agreement is active,
        unexpired and under its run quota. Emits `run_opened`, which wakes the provider to serve it."""
        row = self._executor_row(agent, neg_id)
        if requested_by != row["client"]:
            raise Forbidden(f"{neg_id}: only the client {row['client']} may start runs of this agreement")
        if row["state"] != State.ACCEPTED:
            raise Conflict(f"{neg_id}: the agreement is {row['state']}; runs open only while it is accepted")
        agreement = self.store.agreement(neg_id, row["client"], row["provider"])
        assert agreement is not None
        if now >= agreement.expires_at:
            raise Conflict(f"{neg_id}: the agreement expired at {agreement.expires_at.isoformat()}")
        used = len(self.store.runs(neg_id))
        if agreement.max_runs is not None and used >= agreement.max_runs:
            raise Conflict(f"{neg_id}: all {agreement.max_runs} runs of the agreement are used")
        run = self.store.insert_run(neg_id, requested_by, now)
        self.store.update_negotiation(neg_id, now)
        left = None if agreement.max_runs is None else agreement.max_runs - run.run
        self._emit(neg_id, EventKind.RUN_OPENED, agent, now, state=row["state"], run=run.run,
                   requested_by=requested_by, runs_left=left, package_sha256=agreement.package_sha256)
        return run

    @_mutation
    def report_run(self, now: datetime, agent: str, neg_id: str, run: int, status: str, summary: str,
                   output_sha256: str | None = None) -> RunRecord:
        """Executor: `executing` (the go-ahead: refused once the agreement is no longer accepted),
        then `completed` with the output digest, or `failed`."""
        if status not in RUN_EVENTS:
            raise ExchangeError(f"status must be one of {', '.join(RUN_EVENTS)}")
        self._text(summary, "summary")
        self._sha(output_sha256, "output_sha256")
        row = self._executor_row(agent, neg_id)
        record = self.store.run(neg_id, run)
        if record is None:
            raise NotFound(f"{neg_id} has no run {run}")
        if record.status not in RUN_FROM[status]:
            raise Conflict(f"{neg_id} run {run} is {record.status}; cannot report {status}")
        if status == "executing" and row["state"] != State.ACCEPTED:
            raise Conflict(f"{neg_id}: the agreement is {row['state']}; the run may not start")
        self.store.update_run(neg_id, run, now, status=status, summary=summary, output_sha256=output_sha256)
        self.store.update_negotiation(neg_id, now)
        self._emit(neg_id, RUN_EVENTS[status], agent, now, state=row["state"], run=run, status=status,
                   summary=summary, output_sha256=output_sha256)
        updated = self.store.run(neg_id, run)
        assert updated is not None
        return updated
