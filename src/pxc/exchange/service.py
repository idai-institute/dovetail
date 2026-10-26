"""The exchange's Python API. MCP tools are thin wrappers; tests may call it directly.

Every method takes the acting agent id first. Methods that emit events are coroutines: they first
expire overdue negotiations, then run in one transaction, then wake `wait_events` pollers.
"""
from __future__ import annotations

import asyncio
import functools
import re
import secrets
from collections.abc import Callable, Coroutine
from datetime import datetime
from pathlib import PurePosixPath
from typing import Any, Concatenate

from mcp.server.mcpserver.exceptions import ToolError

from pxc.core.clock import Clock
from pxc.core.digest import canonical, digest, new_neg_id
from pxc.core.models import (AGENT_ID, NEG_ID, AgentCard, Agreement, DeclineCode, Event,
                             EventKind, ExecutorRef, Message, Negotiation, Package, Review, Spec,
                             SpecSource, State)

from .settings import ExchangeSettings
from .states import (EVENT_KIND, EXECUTION_STATUS, Action, Role, TransitionError, check_days,
                     deadline, next_state)
from .store import ExchangeStore, iso

SHA256 = re.compile(r"^[0-9a-f]{64}$")
RECHECK_S = 2.0  # wait_events re-reads the db this often even without a notification
ROLES = ("", "client", "provider", "executor")


class ExchangeError(ToolError):
    """An anticipated refusal; MCP callers receive the message as a tool error."""


def _mutation[**P, T](method: Callable[Concatenate[ExchangeService, datetime, str, P], T]
                      ) -> Callable[Concatenate[ExchangeService, str, P], Coroutine[Any, Any, T]]:
    @functools.wraps(method)
    async def wrapper(self: ExchangeService, agent: str, *args: P.args, **kwargs: P.kwargs) -> T:
        now = self.clock.now()
        try:
            self._expire(now)
            with self.store.transaction():
                return method(self, now, agent, *args, **kwargs)
        finally:
            await self._notify()
    return wrapper


class ExchangeService:
    def __init__(self, store: ExchangeStore, clock: Clock, settings: ExchangeSettings):
        self.store, self.clock, self.settings = store, clock, settings
        self.exchange_id = store.exchange_id
        self._cond: asyncio.Condition | None = None
        self._cond_loop: asyncio.AbstractEventLoop | None = None

    # --- validation helpers -------------------------------------------------------------------

    def _text(self, value: str, name: str) -> str:
        if len(value.encode()) > self.settings.max_text_bytes:
            raise ExchangeError(f"{name} exceeds {self.settings.max_text_bytes} bytes")
        return value

    def _payload(self, value: SpecSource | Package, name: str) -> None:
        size = len(canonical(value))
        if size > self.settings.max_payload_bytes:
            raise ExchangeError(f"{name} is {size} bytes, over the {self.settings.max_payload_bytes} cap")
        for path in value.files:
            parts = PurePosixPath(path).parts
            if not path or path.startswith("/") or "\\" in path or ".." in parts:
                raise ExchangeError(f"{name} has an invalid file path {path!r}")

    def _sha(self, value: str | None, name: str) -> str | None:
        if value is not None and not SHA256.match(value):
            raise ExchangeError(f"{name} must be 64 lowercase hex characters")
        return value

    def _days(self, days: float | None, name: str = "respond_days") -> float | None:
        if days is None:
            return None
        try:
            return check_days(float(days), self.settings, name)
        except TransitionError as error:
            raise ExchangeError(str(error)) from None

    def _party(self, agent: str, neg_id: str, executor_ok: bool = False) -> tuple[dict[str, Any], Role]:
        row = self.store.row(neg_id)
        if row is not None:
            if agent == row["client"]:
                return row, Role.CLIENT
            if agent == row["provider"]:
                return row, Role.PROVIDER
            if executor_ok and agent == row["executor_id"]:
                return row, Role.EXECUTOR
        raise ExchangeError(f"no negotiation {neg_id!r} visible to {agent}")

    @staticmethod
    def _step(row: dict[str, Any], role: Role, action: Action) -> State:
        try:
            return next_state(row["state"], role, action)
        except TransitionError as error:
            raise ExchangeError(f"{row['neg_id']}: {error}") from None

    def _spec(self, neg_id: str, version: int) -> Spec:
        spec = self.store.spec(neg_id, version)
        if spec is None:
            raise ExchangeError(f"{neg_id} has no spec version {version}")
        return spec

    def _negotiation(self, neg_id: str) -> Negotiation:
        negotiation = self.store.negotiation(neg_id)
        assert negotiation is not None
        return negotiation

    def _emit(self, neg_id: str, kind: EventKind, actor: str, now: datetime, **data: Any) -> Event:
        return self.store.insert_event(neg_id, kind, actor, data, now)

    # --- events and deadlines -----------------------------------------------------------------

    def _condition(self) -> asyncio.Condition:
        loop = asyncio.get_running_loop()
        if self._cond is None or self._cond_loop is not loop:
            self._cond, self._cond_loop = asyncio.Condition(), loop
        return self._cond

    async def _notify(self) -> None:
        cond = self._condition()
        async with cond:
            cond.notify_all()

    def _expire(self, now: datetime) -> list[str]:
        expired = []
        with self.store.transaction():
            for row in self.store.overdue(now):
                self.store.update_negotiation(row["neg_id"], now, state=State.EXPIRED, deadline_at=None)
                self._emit(row["neg_id"], EventKind.EXPIRED, "system", now, state=State.EXPIRED,
                           from_state=row["state"], deadline_at=iso(row["deadline_at"]))
                expired.append(row["neg_id"])
        return expired

    async def sweep(self, now: datetime | None = None) -> list[str]:
        """Move every live negotiation past its deadline to `expired`; returns their ids."""
        try:
            return self._expire(now or self.clock.now())
        finally:
            await self._notify()

    async def wait_events(self, agent: str, after: int = 0, timeout_s: float = 30,
                          limit: int = 100) -> dict[str, Any]:
        timeout = max(0.0, min(float(timeout_s), self.settings.wait_cap_s))
        limit = max(1, min(int(limit), 1000))
        loop = asyncio.get_running_loop()
        end = loop.time() + timeout
        cond = self._condition()
        async with cond:
            while True:
                events = self.store.events_for(agent, after, limit)
                remaining = end - loop.time()
                if events or remaining <= 0:
                    break
                try:
                    await asyncio.wait_for(cond.wait(), min(remaining, RECHECK_S))
                except TimeoutError:
                    pass
        return {"events": events, "last_event_id": events[-1].event_id if events else after}

    # --- directory ----------------------------------------------------------------------------

    def whoami(self, agent: str) -> dict[str, Any]:
        return {"agent_id": agent, "exchange_id": self.exchange_id}

    def register_provider(self, agent: str, card: AgentCard) -> dict[str, Any]:
        if card.agent_id != agent:
            raise ExchangeError(f"card.agent_id {card.agent_id!r} must be the caller {agent!r}")
        if len(canonical(card)) > self.settings.max_text_bytes:
            raise ExchangeError(f"card exceeds {self.settings.max_text_bytes} bytes")
        self.store.put_card(card, self.clock.now())
        return {"ok": True}

    def list_providers(self, query: str = "", family: str = "") -> dict[str, Any]:
        words = query.lower().split()
        found = []
        for card in self.store.cards():
            haystack = " ".join([card.agent_id, card.display_name, card.description, *card.families]).lower()
            if (not family or family in card.families) and all(w in haystack for w in words):
                found.append(card)
        return {"providers": found}

    def get_card(self, agent_id: str) -> AgentCard:
        card = self.store.card(agent_id)
        if card is None:
            raise ExchangeError(f"no provider card for {agent_id!r}")
        return card

    # --- reading ------------------------------------------------------------------------------

    def get_negotiation(self, agent: str, neg_id: str) -> Negotiation:
        self._party(agent, neg_id, executor_ok=True)
        return self._negotiation(neg_id)

    def list_negotiations(self, agent: str, state: str = "", role: str = "") -> dict[str, Any]:
        if state and state not in set(State):
            raise ExchangeError(f"unknown state {state!r}; one of {', '.join(State)}")
        if role not in ROLES:
            raise ExchangeError(f"role must be one of {ROLES}")
        return {"negotiations": self.store.summaries(agent, state, role)}

    def fetch_spec(self, agent: str, neg_id: str, version: int | None = None) -> Spec:
        row, _ = self._party(agent, neg_id)
        return self._spec(neg_id, row["spec_version"] if version is None else version)

    def fetch_package(self, agent: str, neg_id: str, round: int | None = None) -> dict[str, Any]:
        row, _ = self._party(agent, neg_id, executor_ok=True)
        number: int = row["round"] if round is None else round
        found = self.store.proposal(neg_id, number)
        if found is None:
            raise ExchangeError(f"{neg_id} has no proposal for round {number}")
        proposal, package = found
        return {"round": proposal.round, "package_sha256": proposal.package_sha256,
                "package": package, "executor": proposal.executor}

    # --- negotiation --------------------------------------------------------------------------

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
            raise ExchangeError(f"neg_id {neg_id} is already in use")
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
                respond_days: float | None = None) -> dict[str, Any]:
        self._payload(package, "package")
        self._text(notes, "notes")
        days = self._days(respond_days)
        row, role = self._party(agent, neg_id)
        to = self._step(row, role, Action.PROPOSE)
        round = row["round"] + 1
        sha = self.store.insert_proposal(neg_id, round, row["spec_version"], package, executor, notes, now)
        due = deadline(Action.PROPOSE, to, now, self.settings, days=days)
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due, round=round)
        self._emit(neg_id, EVENT_KIND[Action.PROPOSE], agent, now, state=to, round=round,
                   package_sha256=sha, spec_version=row["spec_version"],
                   executor_id=executor and executor.executor_id, deadline_at=iso(due))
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
            raise ExchangeError(f"{neg_id}: round {round} is not the latest round {row['round']}")
        found = self.store.proposal(neg_id, round)
        assert found is not None
        proposal = found[0]
        if package_sha256 != proposal.package_sha256:
            raise ExchangeError(f"{neg_id}: package_sha256 does not match round {round}")
        spec = self._spec(neg_id, row["spec_version"])
        agreement = Agreement(
            exchange_id=self.exchange_id, neg_id=neg_id, round=round, spec_version=spec.version,
            spec_source_sha256=spec.source_sha256, package_sha256=package_sha256,
            executor=proposal.executor, client=row["client"], provider=row["provider"], at=now)
        self.store.insert_agreement(agreement)
        due = deadline(Action.ACCEPT, to, now, self.settings)
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due)
        self._emit(neg_id, EVENT_KIND[Action.ACCEPT], agent, now, state=to, round=round,
                   package_sha256=package_sha256, spec_version=spec.version,
                   spec_source_sha256=spec.source_sha256,
                   executor_id=proposal.executor and proposal.executor.executor_id,
                   deadline_at=iso(due))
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
    def send_message(self, now: datetime, agent: str, neg_id: str, text: str) -> Message:
        self._text(text, "text")
        row, _ = self._party(agent, neg_id)
        message = Message(sender=agent, text=text, at=now)
        self.store.insert_message(neg_id, message)
        self.store.update_negotiation(neg_id, now)
        self._emit(neg_id, EventKind.MESSAGE, agent, now, state=row["state"], text=text)
        return message

    # --- human review -------------------------------------------------------------------------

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
            raise ExchangeError(f"{neg_id} has no review {review_id!r}")
        if review.requested_by != agent:
            raise ExchangeError(f"only {review.requested_by} (who requested it) may decide {review_id}")
        if review.status != "pending":
            raise ExchangeError(f"{review_id} was already {review.status}")
        review = review.model_copy(update={"status": decision, "note": note, "decided_at": now})
        self.store.put_review(neg_id, review)
        self.store.update_negotiation(neg_id, now)
        self._emit(neg_id, EventKind.REVIEW_DECIDED, f"human:{agent}", now, state=row["state"],
                   review_id=review_id, decision=decision, note=note)
        return review

    # --- execution ----------------------------------------------------------------------------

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
            raise ExchangeError(f"{neg_id}: only the agreement's executor may report execution")
        to = self._step(row, Role.EXECUTOR, action)
        agreement = self.store.agreement(neg_id, row["client"], row["provider"])
        assert agreement is not None
        due = deadline(action, to, now, self.settings, current=row["deadline_at"])
        self.store.update_negotiation(neg_id, now, state=to, deadline_at=due)
        self._emit(neg_id, EVENT_KIND[action], agent, now, state=to, status=status, summary=summary,
                   output_sha256=output_sha256, round=agreement.round,
                   package_sha256=agreement.package_sha256)
        return self._negotiation(neg_id)
