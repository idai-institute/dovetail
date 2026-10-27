import asyncio
from datetime import datetime, timedelta

import pytest
from exchange_helpers import Flow

from pxc.core.mcp_client import ToolCallError
from pxc.exchange.server import build_server
from pxc.exchange.settings import ExchangeSettings


def at(value: str) -> datetime:
    return datetime.fromisoformat(value)


async def test_sweep_expires_after_the_deadline(flow, ex, clock):
    neg = await flow.pose()
    other = await flow.pose(respond_days=10)
    clock.advance(days=3)
    assert await ex.sweep(clock.now()) == []
    clock.advance(seconds=1)
    assert await ex.sweep(clock.now()) == [neg["neg_id"]]
    assert await ex.sweep(clock.now()) == []
    expired = await flow("bob", "get_negotiation", neg_id=neg["neg_id"])
    assert expired["state"] == "expired" and expired["deadline_at"] is None
    event = (await flow.events("alice"))[-1]
    assert event["kind"] == "expired" and event["actor"] == "system"
    assert event["data"] == {"state": "expired", "from_state": "posed", "deadline_at": neg["deadline_at"]}
    assert (await flow("bob", "get_negotiation", neg_id=other["neg_id"]))["state"] == "posed"
    assert await ex.sweep(clock.now() + timedelta(days=8)) == [other["neg_id"]]


async def test_late_actions_expire_first(flow, clock):
    neg_id = (await flow.pose())["neg_id"]
    clock.advance(days=3, seconds=1)
    with pytest.raises(ToolCallError, match="cannot propose in state expired"):
        await flow.propose(neg_id)
    assert [e["kind"] for e in await flow.events("bob")] == ["posed", "expired"]


async def test_each_state_has_its_deadline(flow, ex, clock):
    neg_id = (await flow.pose(respond_days=1))["neg_id"]
    clock.advance(hours=23)
    proposed = await flow.propose(neg_id, respond_days=0.5)
    assert at(proposed["negotiation"]["deadline_at"]) == clock.now() + timedelta(hours=12)
    clock.advance(hours=11)
    countered = await flow("alice", "counter", neg_id=neg_id, english="more")
    assert at(countered["deadline_at"]) == clock.now() + timedelta(days=3)
    clock.advance(days=2)
    proposed = await flow.propose(neg_id, "r2")
    clock.advance(days=1)
    accepted = await flow.accept(neg_id, proposed)
    # The agreement's deadline is its expiry: the default terms give 30 days of runs.
    assert at(accepted["deadline_at"]) == clock.now() + timedelta(days=30)
    clock.advance(days=29)
    await flow("exe", "open_run", neg_id=neg_id, requested_by="alice")
    await flow("exe", "report_run", neg_id=neg_id, run=1, status="executing", summary="slow")
    clock.advance(days=1, seconds=1)
    assert await ex.sweep(clock.now()) == [neg_id]
    event = (await flow.events("exe"))[-1]
    assert event["kind"] == "expired" and event["data"]["from_state"] == "accepted"
    # A run that already started may still report its result after the agreement expired.
    done = await flow("exe", "report_run", neg_id=neg_id, run=1, status="completed", summary="ok")
    assert done["status"] == "completed"


async def test_review_extends_deadline_up_to_the_cap(flow, clock):
    neg_id = (await flow.pose())["neg_id"]
    await flow.propose(neg_id)
    proposed_deadline = clock.now() + timedelta(days=2)
    review = await flow("alice", "request_human_review", neg_id=neg_id, summary="spec ok?")
    assert review["status"] == "pending" and review["requested_by"] == "alice"
    assert review["review_id"].startswith("rv_")
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "reviewing" and at(neg["deadline_at"]) == proposed_deadline + timedelta(days=2)
    assert neg["reviews"] == [review]
    for _ in range(3):
        await flow("alice", "request_human_review", neg_id=neg_id, summary="again", extend_days=2)
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "reviewing" and at(neg["deadline_at"]) == clock.now() + timedelta(days=7)
    assert len(neg["reviews"]) == 4
    event = [e for e in await flow.events("bob") if e["kind"] == "review_requested"][0]
    assert event["data"]["review_id"] == review["review_id"] and event["data"]["state"] == "reviewing"
    with pytest.raises(ToolCallError, match="extend_days must be in"):
        await flow("alice", "request_human_review", neg_id=neg_id, summary="", extend_days=-1)


async def test_provider_review_keeps_state(flow, clock):
    neg_id = (await flow.pose())["neg_id"]
    await flow("bob", "request_human_review", neg_id=neg_id, summary="serve them?", extend_days=1)
    neg = await flow("bob", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "posed" and at(neg["deadline_at"]) == clock.now() + timedelta(days=4)


async def test_review_decision_only_by_requester(flow):
    neg_id = (await flow.pose())["neg_id"]
    await flow.propose(neg_id)
    review = await flow("alice", "request_human_review", neg_id=neg_id, summary="ok?")
    decide = {"neg_id": neg_id, "review_id": review["review_id"]}
    with pytest.raises(ToolCallError, match="only alice"):
        await flow("bob", "post_review_decision", decision="approved", **decide)
    with pytest.raises(ToolCallError, match="visible to carol"):
        await flow("carol", "post_review_decision", decision="approved", **decide)
    with pytest.raises(ToolCallError, match="decision must be"):
        await flow("alice", "post_review_decision", decision="maybe", **decide)
    with pytest.raises(ToolCallError, match="no review"):
        await flow("alice", "post_review_decision", neg_id=neg_id, review_id="rv_x", decision="approved")
    decided = await flow("alice", "post_review_decision", decision="approved", note="lgtm", **decide)
    assert decided["status"] == "approved" and decided["note"] == "lgtm" and decided["decided_at"]
    with pytest.raises(ToolCallError, match="already approved"):
        await flow("alice", "post_review_decision", decision="rejected", **decide)
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "reviewing" and neg["reviews"] == [decided]
    event = (await flow.events("bob"))[-1]
    assert event["kind"] == "review_decided" and event["actor"] == "human:alice"
    assert event["data"] | {"note": ""} == {"state": "reviewing", "review_id": review["review_id"],
                                            "decision": "approved", "note": ""}


async def test_sweeper_runs_in_background(db_path, clock):
    ex = build_server(db_path, "ex_sweep", clock, ExchangeSettings(sweep_interval_s=0.02))
    flow = Flow(ex, clock)
    neg_id = (await flow.pose())["neg_id"]
    task = asyncio.create_task(ex.sweeper())
    try:
        await asyncio.sleep(0.05)
        assert (await flow("alice", "get_negotiation", neg_id=neg_id))["state"] == "posed"
        clock.advance(days=4)
        for _ in range(100):
            if (await flow("alice", "get_negotiation", neg_id=neg_id))["state"] == "expired":
                break
            await asyncio.sleep(0.02)
        assert (await flow("alice", "get_negotiation", neg_id=neg_id))["state"] == "expired"
    finally:
        task.cancel()
        await asyncio.gather(task, return_exceptions=True)
