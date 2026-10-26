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
    START = "start"
    COMPLETE = "complete"
    FAIL = "fail"
    EXPIRE = "expire"


class TransitionError(ValueError):
    pass


LIVE = frozenset(State) - TERMINAL
_WITHDRAWABLE = {s: State.WITHDRAWN for s in LIVE - {State.EXECUTING}}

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
    (Action.START, Role.EXECUTOR): {State.ACCEPTED: State.EXECUTING},
    (Action.COMPLETE, Role.EXECUTOR): {State.ACCEPTED: State.COMPLETED, State.EXECUTING: State.COMPLETED},
    (Action.FAIL, Role.EXECUTOR): {State.ACCEPTED: State.FAILED, State.EXECUTING: State.FAILED},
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
    Action.START: EventKind.EXECUTING,
    Action.COMPLETE: EventKind.COMPLETED,
    Action.FAIL: EventKind.FAILED,
    Action.EXPIRE: EventKind.EXPIRED,
}

EXECUTION_STATUS: dict[str, Action] = {
    "executing": Action.START, "completed": Action.COMPLETE, "failed": Action.FAIL}

# Which setting gives the default number of days the next party has to act.
DEFAULT_DAYS: dict[Action, str] = {
    Action.POSE: "provider_respond_days",
    Action.PROPOSE: "client_respond_days",
    Action.COUNTER: "provider_respond_days",
    Action.ACCEPT: "execute_days",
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

    Terminal states have none; `START` keeps the execution deadline; `REQUEST_REVIEW` extends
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
