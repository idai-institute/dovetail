from datetime import UTC, datetime, timedelta

import pytest

from pxc.core.models import TERMINAL, State
from pxc.exchange.settings import ExchangeSettings
from pxc.exchange.states import (EVENT_KIND, RUN_EVENTS, RUN_FROM, Action, Role, TransitionError, allowed,
                                 allowed_actions, check_days, deadline, next_state)

S = State
LIVE = set(State) - TERMINAL

# Written out independently of states.RULES: (action, role, from) -> to.
EXPECTED: dict[tuple[Action, Role, State], State] = {
    (Action.PROPOSE, Role.PROVIDER, S.POSED): S.PROPOSED,
    (Action.PROPOSE, Role.PROVIDER, S.COUNTERED): S.PROPOSED,
    (Action.DECLINE, Role.PROVIDER, S.POSED): S.DECLINED,
    (Action.DECLINE, Role.PROVIDER, S.COUNTERED): S.DECLINED,
    (Action.DECLINE, Role.CLIENT, S.PROPOSED): S.DECLINED,
    (Action.DECLINE, Role.CLIENT, S.REVIEWING): S.DECLINED,
    (Action.COUNTER, Role.CLIENT, S.PROPOSED): S.COUNTERED,
    (Action.COUNTER, Role.CLIENT, S.REVIEWING): S.COUNTERED,
    (Action.ACCEPT, Role.CLIENT, S.PROPOSED): S.ACCEPTED,
    (Action.ACCEPT, Role.CLIENT, S.REVIEWING): S.ACCEPTED,
    (Action.REQUEST_REVIEW, Role.CLIENT, S.PROPOSED): S.REVIEWING,
    (Action.REQUEST_REVIEW, Role.CLIENT, S.REVIEWING): S.REVIEWING,
    (Action.REQUEST_REVIEW, Role.PROVIDER, S.POSED): S.POSED,
    (Action.REQUEST_REVIEW, Role.PROVIDER, S.COUNTERED): S.COUNTERED,
    (Action.CLOSE, Role.CLIENT, S.ACCEPTED): S.CLOSED,
    (Action.CLOSE, Role.PROVIDER, S.ACCEPTED): S.CLOSED,
    **{(Action.WITHDRAW, role, state): S.WITHDRAWN
       for role in (Role.CLIENT, Role.PROVIDER) for state in LIVE - {S.ACCEPTED}},
    **{(Action.EXPIRE, Role.SYSTEM, state): S.EXPIRED for state in LIVE},
}

ALL = [(a, r, s) for a in Action if a is not Action.POSE for r in Role for s in State]


@pytest.mark.parametrize(("action", "role", "state"), ALL)
def test_transition_table_is_exhaustive(action: Action, role: Role, state: State):
    expected = EXPECTED.get((action, role, state))
    assert allowed(state, role, action) is (expected is not None)
    if expected is None:
        with pytest.raises(TransitionError):
            next_state(state, role, action)
    else:
        assert next_state(state, role, action) is expected


def test_terminal_states_allow_nothing():
    for state in TERMINAL:
        for role in Role:
            assert allowed_actions(state, role) == frozenset()


def test_allowed_actions_and_event_kinds():
    assert allowed_actions(S.PROPOSED, Role.CLIENT) == {
        Action.DECLINE, Action.COUNTER, Action.ACCEPT, Action.WITHDRAW, Action.REQUEST_REVIEW}
    # An accepted negotiation is a standing agreement: it ends by close or expiry, never withdraw.
    assert allowed_actions(S.ACCEPTED, Role.CLIENT) == {Action.CLOSE}
    assert allowed_actions(S.ACCEPTED, Role.PROVIDER) == {Action.CLOSE}
    assert allowed_actions(S.ACCEPTED, Role.EXECUTOR) == frozenset()
    assert set(EVENT_KIND) == set(Action)


def test_run_status_transitions():
    assert set(RUN_EVENTS) == set(RUN_FROM) == {"executing", "completed", "failed"}
    assert RUN_FROM["executing"] == {"opened"}
    assert RUN_FROM["completed"] == {"executing"}
    assert RUN_FROM["failed"] == {"opened", "executing"}


NOW = datetime(2026, 3, 1, tzinfo=UTC)
CFG = ExchangeSettings()


def test_default_deadlines():
    assert deadline(Action.POSE, S.POSED, NOW, CFG) == NOW + timedelta(days=3)
    assert deadline(Action.PROPOSE, S.PROPOSED, NOW, CFG) == NOW + timedelta(days=2)
    assert deadline(Action.COUNTER, S.COUNTERED, NOW, CFG) == NOW + timedelta(days=3)
    assert deadline(Action.PROPOSE, S.PROPOSED, NOW, CFG, days=0.5) == NOW + timedelta(hours=12)
    current = NOW + timedelta(days=5)
    # Acceptance keeps the expiry the caller computed from the agreed terms.
    assert deadline(Action.ACCEPT, S.ACCEPTED, NOW, CFG, current=current) == current
    for action, to in [(Action.DECLINE, S.DECLINED), (Action.WITHDRAW, S.WITHDRAWN),
                       (Action.CLOSE, S.CLOSED), (Action.EXPIRE, S.EXPIRED)]:
        assert deadline(action, to, NOW, CFG, current=current) is None


def test_review_deadline_extends_caps_and_never_shortens():
    review = Action.REQUEST_REVIEW
    current = NOW + timedelta(days=2)
    assert deadline(review, S.REVIEWING, NOW, CFG, current=current, days=2) == NOW + timedelta(days=4)
    assert deadline(review, S.REVIEWING, NOW, CFG, current=current, days=30) == NOW + timedelta(days=7)
    far = NOW + timedelta(days=20)
    assert deadline(review, S.REVIEWING, NOW, CFG, current=far, days=2) == far
    assert deadline(review, S.POSED, NOW, CFG, current=current, days=0) == current


def test_check_days():
    assert check_days(2, CFG) == 2
    for bad in (0, -1, float("inf"), float("nan"), CFG.max_respond_days + 1):
        with pytest.raises(TransitionError):
            check_days(bad, CFG)
