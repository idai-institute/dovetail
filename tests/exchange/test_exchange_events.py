import asyncio
import time

from exchange_helpers import Flow, spec_source

from pxc.core.models import SpecSource
from pxc.exchange import service
from pxc.exchange.server import build_server
from pxc.exchange.settings import ExchangeSettings


async def _waiting(flow: Flow, agent: str, **arguments) -> asyncio.Task:
    task = asyncio.create_task(flow(agent, "wait_events", **arguments))
    await asyncio.sleep(0.2)
    assert not task.done()
    return task


async def test_wait_events_wakes_on_new_event(flow):
    neg_id = (await flow.pose())["neg_id"]
    first = await flow("bob", "wait_events", after=0, timeout_s=5)
    assert [e["kind"] for e in first["events"]] == ["posed"]
    task = await _waiting(flow, "bob", after=first["last_event_id"], timeout_s=20)
    sent = time.monotonic()
    await flow("alice", "send_message", neg_id=neg_id, text="ping")
    got = await asyncio.wait_for(task, 5)
    assert time.monotonic() - sent < service.RECHECK_S / 2  # woken by the condition, not the re-check
    assert [e["kind"] for e in got["events"]] == ["message"]
    assert got["events"][0]["data"]["text"] == "ping"
    assert got["last_event_id"] == got["events"][0]["event_id"] > first["last_event_id"]


async def test_wait_events_respects_visibility(flow):
    neg_id = (await flow.pose())["neg_id"]
    carol = await _waiting(flow, "carol", after=0, timeout_s=0.6)
    exe = await _waiting(flow, "exe", after=0, timeout_s=10)
    proposed = await flow.propose(neg_id)
    got = await carol
    assert got == {"events": [], "last_event_id": 0}
    assert not exe.done()
    await flow.accept(neg_id, proposed)
    got = await asyncio.wait_for(exe, 5)
    assert [e["kind"] for e in got["events"]] == ["posed", "proposed", "accepted"]


async def test_wait_events_paging_and_cap(db_path, clock):
    ex = build_server(db_path, "ex_events", clock, ExchangeSettings(wait_cap_s=0.3))
    flow = Flow(ex, clock)
    neg_id = (await flow.pose())["neg_id"]
    for text in ("a", "b", "c"):
        await flow("alice", "send_message", neg_id=neg_id, text=text)
    page = await flow("bob", "wait_events", after=0, limit=2)
    assert [e["kind"] for e in page["events"]] == ["posed", "message"]
    rest = await flow("bob", "wait_events", after=page["last_event_id"], limit=10)
    assert [e["data"]["text"] for e in rest["events"]] == ["b", "c"]
    start = time.monotonic()
    empty = await flow("bob", "wait_events", after=rest["last_event_id"], timeout_s=1000)
    assert empty == {"events": [], "last_event_id": rest["last_event_id"]}
    assert time.monotonic() - start < 2


async def test_service_api_wakes_waiters_directly(ex):
    waiter = asyncio.create_task(ex.service.wait_events("bob", after=0, timeout_s=10))
    await asyncio.sleep(0.05)
    neg = await ex.service.pose_problem("alice", "bob", "t", "e", SpecSource.model_validate(spec_source()))
    got = await asyncio.wait_for(waiter, 1)
    assert [(e.neg_id, e.kind) for e in got["events"]] == [(neg.neg_id, "posed")]
