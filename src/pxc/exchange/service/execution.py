"""Execution reports from the agreement's executor."""
from __future__ import annotations

from datetime import datetime

from pxc.core.models import Negotiation

from ..states import EVENT_KIND, EXECUTION_STATUS, Role, deadline
from .base import ExchangeError, Forbidden
from .events import EventsMixin, _mutation


class ExecutionMixin(EventsMixin):

    @_mutation
    def report_execution(self, now: datetime, agent: str, neg_id: str, status: str, summary: str,
                         output_sha256: str | None = None) -> Negotiation:
        action = EXECUTION_STATUS.get(status)
        if action is None:
            raise ExchangeError(f"status must be one of {', '.join(EXECUTION_STATUS)}")
        self._text(summary, "summary")
        self._sha(output_sha256, "output_sha256")
        row, _ = self._party(agent, neg_id, executor_ok=True)
        if agent != row["executor_id"]:
            raise Forbidden(f"{neg_id}: only the agreement's executor may report execution")
        to = self._step(row, Role.EXECUTOR, action)
        agreement = self.store.agreement(neg_id, row["client"], row["provider"])
        assert agreement is not None
        due = deadline(action, to, now, self.settings, current=row["deadline_at"])
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due)
        self._emit(neg_id, EVENT_KIND[action], agent, now, state=to, status=status, summary=summary,
                   output_sha256=output_sha256, round=agreement.round,
                   package_sha256=agreement.package_sha256)
        return self._negotiation(neg_id)
