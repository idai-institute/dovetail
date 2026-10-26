"""Human review: request a review and record the human's decision."""
from __future__ import annotations

import secrets
from datetime import datetime

from pxc.core.models import EventKind, Review

from ..states import EVENT_KIND, Action, deadline
from ..store import iso
from .base import Conflict, ExchangeError, Forbidden, NotFound
from .events import EventsMixin, _mutation


class ReviewMixin(EventsMixin):

    @_mutation
    def request_human_review(self, now: datetime, agent: str, neg_id: str, summary: str,
                             extend_days: float = 2) -> Review:
        self._text(summary, "summary")
        if not 0 <= float(extend_days) <= self.settings.max_respond_days:
            raise ExchangeError(f"extend_days must be in [0, {self.settings.max_respond_days}]")
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.REQUEST_REVIEW)
        review = Review(review_id="rv_" + secrets.token_hex(6), requested_by=agent, summary=summary,
                        requested_at=now)
        self.store.put_review(neg_id, review)
        due = deadline(Action.REQUEST_REVIEW, to, now, self.settings, current=row["deadline_at"],
                       days=float(extend_days))
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due)
        self._emit(neg_id, EVENT_KIND[Action.REQUEST_REVIEW], agent, now, state=to,
                   review_id=review.review_id, requested_by=agent, summary=summary,
                   deadline_at=iso(due))
        return review

    @_mutation
    def post_review_decision(self, now: datetime, agent: str, neg_id: str, review_id: str,
                             decision: str, note: str = "") -> Review:
        if decision not in ("approved", "rejected"):
            raise ExchangeError("decision must be 'approved' or 'rejected'")
        self._text(note, "note")
        row, _ = self._party(agent, neg_id)
        review = self.store.review(neg_id, review_id)
        if review is None:
            raise NotFound(f"{neg_id} has no review {review_id!r}")
        if review.requested_by != agent:
            raise Forbidden(f"only {review.requested_by} (who requested it) may decide {review_id}")
        if review.status != "pending":
            raise Conflict(f"{review_id} was already {review.status}")
        review = review.model_copy(update={"status": decision, "note": note, "decided_at": now})
        self.store.put_review(neg_id, review)
        self.store.update_negotiation(neg_id, now)
        self._emit(neg_id, EventKind.REVIEW_DECIDED, f"human:{agent}", now, state=row["state"],
                   review_id=review_id, decision=decision, note=note)
        return review
