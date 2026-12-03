"""Negotiation moves: pose, propose, decline, counter, accept, withdraw, close, message."""
from __future__ import annotations

from datetime import datetime, timedelta
from typing import Any

from pxc.core.digest import digest, new_neg_id
from pxc.core.models import (AGENT_ID, NEG_ID, Agreement, DeclineCode, EventKind, ExecutorRef,
                             Message, Negotiation, Package, Spec, SpecSource, State, Terms)

from ..states import EVENT_KIND, Action, deadline
from ..store import iso
from .base import Conflict, ExchangeError
from .events import EventsMixin, _mutation


class NegotiationMixin(EventsMixin):

    @_mutation
    def pose_problem(self, now: datetime, agent: str, provider: str, title: str, english: str,
                     spec_source: SpecSource, seal_sha256: str | None = None,
                     respond_days: float | None = None, neg_id: str | None = None) -> Negotiation:
        if not AGENT_ID.match(provider) or provider == agent:
            raise ExchangeError(f"invalid provider {provider!r}")
        self._text(title, "title")
        self._text(english, "english")
        self._payload(spec_source, "spec_source")
        self._sha(seal_sha256, "seal_sha256")
        days = self._days(respond_days)
        if neg_id is None:
            neg_id = new_neg_id()
            while self.store.exists(neg_id):
                neg_id = new_neg_id()
        elif not NEG_ID.match(neg_id):
            raise ExchangeError(f"neg_id must match {NEG_ID.pattern}")
        elif self.store.exists(neg_id):
            raise Conflict(f"neg_id {neg_id} is already in use")
        spec = Spec(version=1, english=english, source=spec_source, source_sha256=digest(spec_source),
                    seal_sha256=seal_sha256)
        due = deadline(Action.POSE, State.POSED, now, self.settings, days=days)
        self.store.insert_negotiation(neg_id, agent, provider, title, State.POSED, due, now)
        self.store.insert_spec(neg_id, spec, now)
        self._emit(neg_id, EVENT_KIND[Action.POSE], agent, now, state=State.POSED, title=title,
                   client=agent, provider=provider, spec_version=1, source_sha256=spec.source_sha256,
                   seal_sha256=seal_sha256, deadline_at=iso(due))
        return self._negotiation(neg_id)

    @_mutation
    def propose(self, now: datetime, agent: str, neg_id: str, package: Package,
                executor: ExecutorRef | None = None, notes: str = "",
                respond_days: float | None = None, terms: Terms | None = None) -> dict[str, Any]:
        self._payload(package, "package")
        self._text(notes, "notes")
        days = self._days(respond_days)
        terms = terms or Terms()
        if terms.valid_days > self.settings.max_agreement_days:
            raise ExchangeError(f"terms.valid_days must be at most {self.settings.max_agreement_days}")
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.PROPOSE)
        round = row["round"] + 1
        sha = self.store.insert_proposal(neg_id, round, row["spec_version"], package, executor, notes, now,
                                         terms)
        due = deadline(Action.PROPOSE, to, now, self.settings, days=days)
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due, round=round)
        self._emit(neg_id, EVENT_KIND[Action.PROPOSE], agent, now, state=to, round=round,
                   package_sha256=sha, spec_version=row["spec_version"],
                   executor_id=executor and executor.executor_id, terms=terms.model_dump(),
                   deadline_at=iso(due))
        return {"negotiation": self._negotiation(neg_id), "package_sha256": sha}

    @_mutation
    def decline(self, now: datetime, agent: str, neg_id: str, code: str, reason: str) -> Negotiation:
        if code not in set(DeclineCode):
            raise ExchangeError(f"unknown decline code {code!r}; one of {', '.join(DeclineCode)}")
        self._text(reason, "reason")
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.DECLINE)
        record = {"by": agent, "code": code, "reason": reason}
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=None, decline=record)
        self._emit(neg_id, EVENT_KIND[Action.DECLINE], agent, now, state=to, from_state=row["state"],
                   **record)
        return self._negotiation(neg_id)

    @_mutation
    def counter(self, now: datetime, agent: str, neg_id: str, english: str,
                spec_source: SpecSource | None = None, seal_sha256: str | None = None,
                respond_days: float | None = None) -> Negotiation:
        self._text(english, "english")
        self._sha(seal_sha256, "seal_sha256")
        days = self._days(respond_days)
        if spec_source is None and seal_sha256 is not None:
            raise ExchangeError("seal_sha256 needs a new spec_source")
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.COUNTER)
        version = row["spec_version"]
        if spec_source is not None:
            self._payload(spec_source, "spec_source")
            version += 1
            source_sha256 = digest(spec_source)
            self.store.insert_spec(neg_id, Spec(version=version, english=english, source=spec_source,
                                                source_sha256=source_sha256, seal_sha256=seal_sha256), now)
        else:
            source_sha256 = self._spec(neg_id, version).source_sha256
        self.store.insert_message(neg_id, Message(sender=agent, text=english, at=now))
        due = deadline(Action.COUNTER, to, now, self.settings, days=days)
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due, spec_version=version)
        self._emit(neg_id, EVENT_KIND[Action.COUNTER], agent, now, state=to, spec_version=version,
                   new_spec=spec_source is not None, source_sha256=source_sha256,
                   seal_sha256=seal_sha256, english=english, deadline_at=iso(due))
        return self._negotiation(neg_id)

    @_mutation
    def accept(self, now: datetime, agent: str, neg_id: str, round: int,
               package_sha256: str) -> Negotiation:
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.ACCEPT)
        if round != row["round"]:
            raise Conflict(f"{neg_id}: round {round} is not the latest round {row['round']}")
        found = self.store.proposal(neg_id, round)
        assert found is not None
        proposal = found[0]
        if package_sha256 != proposal.package_sha256:
            raise Conflict(f"{neg_id}: package_sha256 does not match round {round}")
        spec = self._spec(neg_id, row["spec_version"])
        expires = now + timedelta(days=proposal.terms.valid_days)
        agreement = Agreement(
            exchange_id=self.exchange_id, neg_id=neg_id, round=round, spec_version=spec.version,
            spec_source_sha256=spec.source_sha256, package_sha256=package_sha256,
            executor=proposal.executor, client=row["client"], provider=row["provider"], at=now,
            expires_at=expires, max_runs=proposal.terms.max_runs)
        self.store.insert_agreement(agreement)
        due = deadline(Action.ACCEPT, to, now, self.settings, current=expires)
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due)
        self._emit(neg_id, EVENT_KIND[Action.ACCEPT], agent, now, state=to, round=round,
                   package_sha256=package_sha256, spec_version=spec.version,
                   spec_source_sha256=spec.source_sha256,
                   executor_id=proposal.executor and proposal.executor.executor_id,
                   expires_at=iso(expires), max_runs=proposal.terms.max_runs, deadline_at=iso(due))
        return self._negotiation(neg_id)

    @_mutation
    def withdraw(self, now: datetime, agent: str, neg_id: str, reason: str) -> Negotiation:
        self._text(reason, "reason")
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.WITHDRAW)
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=None)
        self._emit(neg_id, EVENT_KIND[Action.WITHDRAW], agent, now, state=to,
                   from_state=row["state"], by=agent, reason=reason)
        return self._negotiation(neg_id)

    @_mutation
    def close_agreement(self, now: datetime, agent: str, neg_id: str, reason: str) -> Negotiation:
        """Either party ends an active agreement; no further runs may open (open runs finish)."""
        self._text(reason, "reason")
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.CLOSE)
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=None,
                                      closed={"by": agent, "reason": reason})
        self._emit(neg_id, EVENT_KIND[Action.CLOSE], agent, now, state=to, by=agent, reason=reason,
                   runs=len(self.store.runs(neg_id)))
        return self._negotiation(neg_id)

    @_mutation
    def send_message(self, now: datetime, agent: str, neg_id: str, text: str) -> Message:
        self._text(text, "text")
        row, _ = self._party(agent, neg_id)
        message = Message(sender=agent, text=text, at=now)
        self.store.insert_message(neg_id, message)
        self.store.update_negotiation(neg_id, now)
        self._emit(neg_id, EventKind.MESSAGE, agent, now, state=row["state"], text=text)
        return message
