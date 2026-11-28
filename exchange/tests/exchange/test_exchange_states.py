from datetime import UTC, datetime, timedelta

import pytest

from pxc.core.models import TERMINAL, State
from pxc.exchange.settings import ExchangeSettings
from pxc.exchange.states import EVENT_KIND, Action, Role, TransitionError, check_days, deadline, next_state

S = State
LIVE = set(State) - TERMINAL

# keep: Written out independently of states.RULES: (action, role, from) -> to.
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

def test_transition_table_is_exhaustive():
    actual: dict[tuple[Action, Role, State], State] = {}
    for action in Action:
        if action is Action.POSE:
            continue
        for role in Role:
            for state in State:
                try:
                    actual[(action, role, state)] = next_state(state, role, action)
                except TransitionError:
                    pass
    assert actual == EXPECTED
    assert set(EVENT_KIND) == set(Action)


NOW = datetime(2026, 3, 1, tzinfo=UTC)
CFG = ExchangeSettings()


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
