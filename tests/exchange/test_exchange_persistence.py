import pytest
from exchange_helpers import Flow, spec_source

from pxc.core.db import Database
from pxc.exchange.server import build_server


async def test_state_survives_reopening(db_path, clock):
    ex = build_server(db_path, "ex_test", clock)
    token = ex.tokens.issue("alice")
    flow = Flow(ex, clock)
    await flow("bob", "register_provider", card={"agent_id": "bob", "families": ["survey"]})
    neg_id = (await flow.pose())["neg_id"]
    await flow.propose(neg_id)
    await flow("alice", "counter", neg_id=neg_id, english="tighter", spec_source=spec_source("v2"))
    proposed = await flow.propose(neg_id, "r2")
    review = await flow("alice", "request_human_review", neg_id=neg_id, summary="look")
    await flow("alice", "post_review_decision", neg_id=neg_id, review_id=review["review_id"],
               decision="approved")
    await flow.accept(neg_id, proposed)
    await flow("bob", "send_message", neg_id=neg_id, text="thanks")
    before = await flow("alice", "get_negotiation", neg_id=neg_id)
    events = await flow.events("alice")
    package = await flow("exe", "fetch_package", neg_id=neg_id)
    ex.service.store.db.close()

    clock.advance(days=1)
    again = build_server(db_path, "ex_test", clock)
    flow = Flow(again, clock)
    assert again.tokens.lookup(token) == "alice"
    assert await flow("alice", "get_negotiation", neg_id=neg_id) == before
    assert await flow.events("alice") == events
    assert await flow("exe", "fetch_package", neg_id=neg_id) == package
    assert (await flow("alice", "get_card", agent_id="bob"))["families"] == ["survey"]
    done = await flow("exe", "report_execution", neg_id=neg_id, status="completed", summary="ok")
    assert done["state"] == "completed"
    assert (await flow.events("alice", after=events[-1]["event_id"]))[0]["kind"] == "completed"


def test_database_is_bound_to_one_exchange(db_path, clock):
    build_server(db_path, "ex_one", clock).service.store.db.close()
    with pytest.raises(ValueError, match="belongs to exchange 'ex_one'"):
        build_server(Database(db_path), "ex_two", clock)
