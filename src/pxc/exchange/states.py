"""The negotiation state machine as pure data: who may do what in which state, and the deadlines."""
from __future__ import annotations

import math
from datetime import datetime, timedelta
from enum import StrEnum

from pxc.core.models import TERMINAL, EventKind, State

from .settings import ExchangeSettings


class Role(StrEnum):
    CLIENT = "client"
    PROVIDER = "provider"
    EXECUTOR = "executor"
    SYSTEM = "system"


class Action(StrEnum):
    POSE = "pose"
    PROPOSE = "propose"
    DECLINE = "decline"
    COUNTER = "counter"
    ACCEPT = "accept"
    WITHDRAW = "withdraw"
    REQUEST_REVIEW = "request_review"
    CLOSE = "close"
    EXPIRE = "expire"


class TransitionError(ValueError):
    pass


LIVE = frozenset(State) - TERMINAL
# Once accepted, a negotiation is a standing agreement: it ends by `close`, not `withdraw`.
_WITHDRAWABLE = {s: State.WITHDRAWN for s in LIVE - {State.ACCEPTED}}

RULES: dict[tuple[Action, Role], dict[State, State]] = {
    (Action.PROPOSE, Role.PROVIDER): {State.POSED: State.PROPOSED, State.COUNTERED: State.PROPOSED},
    (Action.DECLINE, Role.PROVIDER): {State.POSED: State.DECLINED, State.COUNTERED: State.DECLINED},
    (Action.DECLINE, Role.CLIENT): {State.PROPOSED: State.DECLINED, State.REVIEWING: State.DECLINED},
    (Action.COUNTER, Role.CLIENT): {State.PROPOSED: State.COUNTERED, State.REVIEWING: State.COUNTERED},
    (Action.ACCEPT, Role.CLIENT): {State.PROPOSED: State.ACCEPTED, State.REVIEWING: State.ACCEPTED},
    (Action.WITHDRAW, Role.CLIENT): _WITHDRAWABLE,
    (Action.WITHDRAW, Role.PROVIDER): _WITHDRAWABLE,
    (Action.REQUEST_REVIEW, Role.CLIENT): {State.PROPOSED: State.REVIEWING, State.REVIEWING: State.REVIEWING},
    (Action.REQUEST_REVIEW, Role.PROVIDER): {State.POSED: State.POSED, State.COUNTERED: State.COUNTERED},
    (Action.CLOSE, Role.CLIENT): {State.ACCEPTED: State.CLOSED},
    (Action.CLOSE, Role.PROVIDER): {State.ACCEPTED: State.CLOSED},
    (Action.EXPIRE, Role.SYSTEM): {s: State.EXPIRED for s in LIVE},
}

EVENT_KIND: dict[Action, EventKind] = {
    Action.POSE: EventKind.POSED,
    Action.PROPOSE: EventKind.PROPOSED,
    Action.DECLINE: EventKind.DECLINED,
    Action.COUNTER: EventKind.COUNTERED,
    Action.ACCEPT: EventKind.ACCEPTED,
    Action.WITHDRAW: EventKind.WITHDRAWN,
    Action.REQUEST_REVIEW: EventKind.REVIEW_REQUESTED,
    Action.CLOSE: EventKind.CLOSED,
    Action.EXPIRE: EventKind.EXPIRED,
}

# Run status reported by the executor -> the event it emits, and the statuses it may follow.
RUN_EVENTS: dict[str, EventKind] = {
    "executing": EventKind.RUN_STARTED, "completed": EventKind.RUN_COMPLETED, "failed": EventKind.RUN_FAILED}
RUN_FROM: dict[str, frozenset[str]] = {
    "executing": frozenset({"opened"}), "completed": frozenset({"executing"}),
    "failed": frozenset({"opened", "executing"})}

# Which setting gives the default number of days the next party has to act.
DEFAULT_DAYS: dict[Action, str] = {
    Action.POSE: "provider_respond_days",
    Action.PROPOSE: "client_respond_days",
    Action.COUNTER: "provider_respond_days",
}


def allowed(state: State, role: Role, action: Action) -> bool:
    return state in RULES.get((action, role), {})


def allowed_actions(state: State, role: Role) -> frozenset[Action]:
    return frozenset(a for (a, r), table in RULES.items() if r is role and state in table)


def next_state(state: State, role: Role, action: Action) -> State:
    table = RULES.get((action, role))
    if table is None:
        raise TransitionError(f"the {role} cannot {action}")
    if state not in table:
        raise TransitionError(f"the {role} cannot {action} in state {state}")
    return table[state]


def check_days(days: float, settings: ExchangeSettings, name: str = "days") -> float:
    if not math.isfinite(days) or days <= 0 or days > settings.max_respond_days:
        raise TransitionError(f"{name} must be in (0, {settings.max_respond_days}], got {days}")
    return days


def deadline(action: Action, to_state: State, now: datetime, settings: ExchangeSettings, *,
             current: datetime | None = None, days: float | None = None) -> datetime | None:
    """The deadline after `action` lands in `to_state`.

    Terminal states have none; `ACCEPT` sets the agreement's expiry (computed by the caller and
    passed as `current`); `REQUEST_REVIEW` extends
    `current` by `days` but never past `review_max_days` after `now`, and never shortens it.
    """
    if to_state in TERMINAL:
        return None
    if action is Action.REQUEST_REVIEW:
        extended = (current or now) + timedelta(days=days or 0)
        capped = min(extended, now + timedelta(days=settings.review_max_days))
        return max(capped, current) if current else capped
    if action not in DEFAULT_DAYS:
        return current
    return now + timedelta(days=days if days is not None else getattr(settings, DEFAULT_DAYS[action]))
