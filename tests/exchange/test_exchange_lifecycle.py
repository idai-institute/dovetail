from datetime import datetime, timedelta

import pytest
from exchange_helpers import EXECUTOR, Flow, package, spec_source

from pxc.core.digest import digest
from pxc.core.mcp_client import ToolCallError
from pxc.core.models import Package, SpecSource
from pxc.exchange.server import build_server
from pxc.exchange.settings import ExchangeSettings


def at(value: str) -> datetime:
    return datetime.fromisoformat(value)


async def test_directory(flow):
    assert await flow("bob", "whoami") == {"agent_id": "bob", "exchange_id": "ex_test"}
    card = {"agent_id": "bob", "display_name": "Bob's data", "description": "Serves survey data",
            "families": ["data-access", "survey"], "executors": [EXECUTOR]}
    assert await flow("bob", "register_provider", card=card) == {"ok": True}
    await flow("carol", "register_provider", card={"agent_id": "carol", "families": ["auction"]})
    got = await flow("alice", "get_card", agent_id="bob")
    assert got["display_name"] == "Bob's data" and got["executors"] == [EXECUTOR]
    ids = lambda r: [c["agent_id"] for c in r["providers"]]  # noqa: E731
    assert ids(await flow("alice", "list_providers")) == ["bob", "carol"]
    assert ids(await flow("alice", "list_providers", family="survey")) == ["bob"]
    assert ids(await flow("alice", "list_providers", query="SURVEY data")) == ["bob"]
    assert ids(await flow("alice", "list_providers", query="nothing")) == []
    await flow("bob", "register_provider", card=card | {"display_name": "Bob v2"})
    assert (await flow("alice", "get_card", agent_id="bob"))["display_name"] == "Bob v2"
    with pytest.raises(ToolCallError, match="no provider card"):
        await flow("alice", "get_card", agent_id="nobody")


async def test_happy_path_agreement_and_runs(flow, clock):
    start = clock.now()
    neg = await flow.pose(seal_sha256="a" * 64)
    neg_id = neg["neg_id"]
    assert neg["state"] == "posed" and neg["client"] == "alice" and neg["provider"] == "bob"
    assert neg["exchange_id"] == "ex_test" and neg["round"] == 0 and neg["spec_version"] == 1
    assert at(neg["deadline_at"]) == start + timedelta(days=3)
    spec = neg["specs"][0]
    assert spec["source_sha256"] == digest(SpecSource.model_validate(spec_source()))
    assert spec["seal_sha256"] == "a" * 64

    clock.advance(hours=5)
    proposed = await flow.propose(neg_id, notes="reference package", terms={"valid_days": 10, "max_runs": 3})
    assert proposed["package_sha256"] == digest(Package.model_validate(package()))
    assert proposed["negotiation"]["state"] == "proposed" and proposed["negotiation"]["round"] == 1
    assert proposed["negotiation"]["proposals"][0]["terms"] == {"valid_days": 10, "max_runs": 3}
    assert at(proposed["negotiation"]["deadline_at"]) == clock.now() + timedelta(days=2)
    fetched = await flow("alice", "fetch_package", neg_id=neg_id)
    assert fetched["round"] == 1 and fetched["executor"] == EXECUTOR
    assert digest(fetched["package"]) == proposed["package_sha256"]

    accepted = await flow.accept(neg_id, proposed)
    assert accepted["state"] == "accepted"
    agreement = accepted["agreement"]
    assert at(accepted["deadline_at"]) == at(agreement["expires_at"]) == clock.now() + timedelta(days=10)
    assert agreement["round"] == 1 and agreement["package_sha256"] == proposed["package_sha256"]
    assert agreement["spec_source_sha256"] == spec["source_sha256"] and agreement["spec_version"] == 1
    assert agreement["executor"] == EXECUTOR and agreement["exchange_id"] == "ex_test"
    assert agreement["max_runs"] == 3 and accepted["runs"] == []

    # The agreement is a session: the executor opens numbered runs for the client and reports each.
    for number in (1, 2):
        opened = await flow("exe", "open_run", neg_id=neg_id, requested_by="alice")
        assert opened["run"] == number and opened["status"] == "opened" and opened["requested_by"] == "alice"
        running = await flow("exe", "report_run", neg_id=neg_id, run=number, status="executing", summary="go")
        assert running["status"] == "executing"
        done = await flow("exe", "report_run", neg_id=neg_id, run=number, status="completed", summary="ok",
                          output_sha256=str(number) * 64)
        assert done["status"] == "completed" and done["output_sha256"] == str(number) * 64
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "accepted" and [r["run"] for r in neg["runs"]] == [1, 2]
    assert neg["deadline_at"] == accepted["deadline_at"]

    closed = await flow("alice", "close_agreement", neg_id=neg_id, reason="done")
    assert closed["state"] == "closed" and closed["deadline_at"] is None
    assert closed["closed"] == {"by": "alice", "reason": "done"}
    with pytest.raises(ToolCallError, match="runs open only while it is accepted"):
        await flow("exe", "open_run", neg_id=neg_id, requested_by="alice")

    events = await flow.events("alice")
    assert [e["kind"] for e in events] == ["posed", "proposed", "accepted",
                                           *["run_opened", "run_started", "run_completed"] * 2, "closed"]
    assert [e["actor"] for e in events] == ["alice", "bob", "alice", *["exe"] * 6, "alice"]
    assert all(e["neg_id"] == neg_id and e["exchange_id"] == "ex_test" for e in events)
    ids = [e["event_id"] for e in events]
    assert ids == sorted(ids) and len(set(ids)) == len(ids)
    assert events[0]["data"]["source_sha256"] == spec["source_sha256"]
    assert events[1]["data"].items() >= {"round": 1, "package_sha256": proposed["package_sha256"],
                                         "executor_id": "exe", "state": "proposed"}.items()
    assert events[2]["data"]["spec_source_sha256"] == spec["source_sha256"]
    assert events[2]["data"]["max_runs"] == 3
    assert events[3]["data"].items() >= {"run": 1, "requested_by": "alice", "runs_left": 2}.items()
    assert events[5]["data"].items() >= {"run": 1, "status": "completed", "output_sha256": "1" * 64}.items()
    assert events[-1]["data"] == {"state": "closed", "by": "alice", "reason": "done", "runs": 2}


async def test_run_quota_expiry_and_who_may_open(flow, clock):
    neg_id = (await flow.pose())["neg_id"]
    await flow.accept(neg_id, await flow.propose(neg_id, terms={"valid_days": 2, "max_runs": 1}))
    with pytest.raises(ToolCallError, match="only the client alice may start runs"):
        await flow("exe", "open_run", neg_id=neg_id, requested_by="bob")
    with pytest.raises(ToolCallError, match="only the agreement's executor"):
        await flow("alice", "open_run", neg_id=neg_id, requested_by="alice")
    await flow("exe", "open_run", neg_id=neg_id, requested_by="alice")
    with pytest.raises(ToolCallError, match="all 1 runs of the agreement are used"):
        await flow("exe", "open_run", neg_id=neg_id, requested_by="alice")
    with pytest.raises(ToolCallError, match="run 1 is opened; cannot report completed"):
        await flow("exe", "report_run", neg_id=neg_id, run=1, status="completed", summary="")
    with pytest.raises(ToolCallError, match="has no run 2"):
        await flow("exe", "report_run", neg_id=neg_id, run=2, status="executing", summary="")

    clock.advance(days=3)  # the agreement expires; an open run may not start any more
    with pytest.raises(ToolCallError, match="the agreement is expired; the run may not start"):
        await flow("exe", "report_run", neg_id=neg_id, run=1, status="executing", summary="")
    failed = await flow("exe", "report_run", neg_id=neg_id, run=1, status="failed", summary="expired")
    assert failed["status"] == "failed"
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "expired" and neg["runs"][0]["status"] == "failed"

    other = (await flow.pose())["neg_id"]
    await flow.accept(other, await flow.propose(other, terms={"valid_days": 1}))
    clock.advance(hours=25)
    with pytest.raises(ToolCallError, match="runs open only while it is accepted"):
        await flow("exe", "open_run", neg_id=other, requested_by="alice")
    with pytest.raises(ToolCallError, match="valid_days must be at most"):
        await flow.propose((await flow.pose())["neg_id"], terms={"valid_days": 400})


async def test_counter_loop_with_spec_versions(flow):
    neg_id = (await flow.pose())["neg_id"]
    r1 = await flow.propose(neg_id, "r1")
    countered = await flow("alice", "counter", neg_id=neg_id, english="Also hide field b.",
                           spec_source=spec_source("v2"), seal_sha256="c" * 64)
    assert countered["state"] == "countered" and countered["spec_version"] == 2
    assert [s["version"] for s in countered["specs"]] == [1, 2]
    assert countered["messages"][-1].items() >= {"sender": "alice", "text": "Also hide field b."}.items()

    with pytest.raises(ToolCallError, match="cannot accept in state countered"):
        await flow.accept(neg_id, r1)
    r2 = await flow.propose(neg_id, "r2")
    assert r2["negotiation"]["round"] == 2
    msg_only = await flow("alice", "counter", neg_id=neg_id, english="Please add a proof of b.")
    assert msg_only["spec_version"] == 2 and len(msg_only["specs"]) == 2
    assert len(msg_only["messages"]) == 2
    r3 = await flow.propose(neg_id, "r3")
    final = await flow.accept(neg_id, r3)
    assert final["agreement"]["round"] == 3 and final["agreement"]["spec_version"] == 2
    assert final["agreement"]["spec_source_sha256"] == digest(SpecSource.model_validate(spec_source("v2")))

    assert (await flow("bob", "fetch_spec", neg_id=neg_id))["version"] == 2
    v1 = await flow("bob", "fetch_spec", neg_id=neg_id, version=1)
    assert v1["source"] == spec_source("v1") | {"library": None}
    assert v1["english"] == "Only fields a and b."
    assert (await flow("bob", "fetch_spec", neg_id=neg_id, version=2))["seal_sha256"] == "c" * 64
    with pytest.raises(ToolCallError, match="no spec version 3"):
        await flow("bob", "fetch_spec", neg_id=neg_id, version=3)
    for n, tag in enumerate(["r1", "r2", "r3"], start=1):
        got = await flow("alice", "fetch_package", neg_id=neg_id, round=n)
        assert got["package"]["files"] == package(tag)["files"]
    with pytest.raises(ToolCallError, match="no proposal for round 4"):
        await flow("alice", "fetch_package", neg_id=neg_id, round=4)

    counters = [e for e in await flow.events("bob") if e["kind"] == "countered"]
    assert [e["data"]["spec_version"] for e in counters] == [2, 2]
    assert [e["data"]["new_spec"] for e in counters] == [True, False]
    assert counters[0]["data"]["english"] == "Also hide field b."
    with pytest.raises(ToolCallError, match="seal_sha256 needs a new spec_source"):
        await flow("alice", "counter", neg_id=(await flow.pose())["neg_id"], english="x",
                   seal_sha256="d" * 64)


async def test_decline_by_provider_and_by_client(flow):
    first = (await flow.pose())["neg_id"]
    with pytest.raises(ToolCallError, match="unknown decline code"):
        await flow("bob", "decline", neg_id=first, code="nope", reason="x")
    with pytest.raises(ToolCallError, match="client cannot decline in state posed"):
        await flow("alice", "decline", neg_id=first, code="other", reason="x")
    declined = await flow("bob", "decline", neg_id=first, code="untrusted_client", reason="unknown org")
    assert declined["state"] == "declined" and declined["deadline_at"] is None
    assert declined["decline"] == {"by": "bob", "code": "untrusted_client", "reason": "unknown org"}

    second = (await flow.pose())["neg_id"]
    await flow.propose(second)
    await flow("alice", "request_human_review", neg_id=second, summary="check it")
    declined = await flow("alice", "decline", neg_id=second, code="unsatisfied", reason="leaks b")
    assert declined["decline"]["by"] == "alice" and declined["state"] == "declined"
    with pytest.raises(ToolCallError, match="cannot propose in state declined"):
        await flow.propose(second, "r2")
    kinds = [(e["neg_id"], e["kind"]) for e in await flow.events("alice")]
    assert kinds[-1] == (second, "declined") and (first, "declined") in kinds


async def test_withdraw_before_acceptance_close_after(flow):
    posed = (await flow.pose())["neg_id"]
    withdrawn = await flow("bob", "withdraw", neg_id=posed, reason="busy")
    assert withdrawn["state"] == "withdrawn" and withdrawn["deadline_at"] is None
    with pytest.raises(ToolCallError, match="cannot withdraw in state withdrawn"):
        await flow("alice", "withdraw", neg_id=posed, reason="again")

    proposed = (await flow.pose())["neg_id"]
    await flow.propose(proposed)
    assert (await flow("alice", "withdraw", neg_id=proposed, reason="changed mind"))["state"] == "withdrawn"

    accepted = (await flow.pose())["neg_id"]
    await flow.accept(accepted, await flow.propose(accepted))
    with pytest.raises(ToolCallError, match="cannot withdraw in state accepted"):
        await flow("alice", "withdraw", neg_id=accepted, reason="too late")
    with pytest.raises(ToolCallError, match="cannot close in state posed"):
        await flow("alice", "close_agreement", neg_id=(await flow.pose())["neg_id"], reason="nothing to close")
    closed = await flow("bob", "close_agreement", neg_id=accepted, reason="no longer serving")
    assert closed["state"] == "closed" and closed["closed"]["by"] == "bob"
    withdraws = [e for e in await flow.events("bob") if e["kind"] == "withdrawn"]
    assert [e["data"]["from_state"] for e in withdraws] == ["posed", "proposed"]
    assert withdraws[0]["data"]["reason"] == "busy" and withdraws[0]["actor"] == "bob"


async def test_failed_run_and_messages_in_any_state(flow):
    neg_id = (await flow.pose())["neg_id"]
    await flow.accept(neg_id, await flow.propose(neg_id))
    await flow("exe", "open_run", neg_id=neg_id, requested_by="alice")
    failed = await flow("exe", "report_run", neg_id=neg_id, run=1, status="failed", summary="boom")
    assert failed["status"] == "failed"
    with pytest.raises(ToolCallError, match="status must be one of"):
        await flow("exe", "report_run", neg_id=neg_id, run=1, status="done", summary="")
    message = await flow("bob", "send_message", neg_id=neg_id, text="sorry about that")
    assert message["sender"] == "bob" and message["text"] == "sorry about that"
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    # A failed run does not end the agreement: the client may start another.
    assert neg["state"] == "accepted" and neg["runs"][0]["status"] == "failed"
    assert neg["messages"][-1]["text"] == "sorry about that"
    event = (await flow.events("alice"))[-1]
    assert event["kind"] == "message" and event["data"] == {"state": "accepted", "text": "sorry about that"}
    assert (await flow("exe", "open_run", neg_id=neg_id, requested_by="alice"))["run"] == 2


async def test_client_chosen_neg_id(flow):
    neg = await flow.pose(neg_id="ng_0123456789ab")
    assert neg["neg_id"] == "ng_0123456789ab"
    with pytest.raises(ToolCallError, match="already in use"):
        await flow.pose(neg_id="ng_0123456789ab")
    for bad in ("ng_XYZ", "0123456789ab", "ng_0123456789abc"):
        with pytest.raises(ToolCallError, match="neg_id must match"):
            await flow.pose(neg_id=bad)
    for provider in ("alice", "Bob!"):
        with pytest.raises(ToolCallError, match="invalid provider"):
            await flow.pose(provider=provider)


async def test_accept_requires_latest_round_and_matching_digest(flow):
    neg_id = (await flow.pose())["neg_id"]
    r1 = await flow.propose(neg_id, "r1")
    await flow("alice", "counter", neg_id=neg_id, english="again")
    r2 = await flow.propose(neg_id, "r2")
    with pytest.raises(ToolCallError, match="round 1 is not the latest round 2"):
        await flow.accept(neg_id, r1)
    with pytest.raises(ToolCallError, match="package_sha256 does not match"):
        await flow("alice", "accept", neg_id=neg_id, round=2, package_sha256=r1["package_sha256"])
    with pytest.raises(ToolCallError, match="round 3 is not the latest"):
        await flow("alice", "accept", neg_id=neg_id, round=3, package_sha256=r2["package_sha256"])
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "proposed" and neg["agreement"] is None
    assert (await flow.accept(neg_id, r2))["agreement"]["package_sha256"] == r2["package_sha256"]


async def test_size_caps_and_path_checks(db_path, clock):
    settings = ExchangeSettings(max_payload_bytes=2000, max_text_bytes=100)
    flow = Flow(build_server(db_path, "ex_small", clock, settings), clock)
    big = spec_source() | {"files": {"Dovetail/Big.lean": "x" * 3000}}
    with pytest.raises(ToolCallError, match="spec_source is .* over the 2000 cap"):
        await flow.pose(spec_source=big)
    with pytest.raises(ToolCallError, match="english exceeds 100 bytes"):
        await flow.pose(english="é" * 51)
    with pytest.raises(ToolCallError, match="invalid file path"):
        await flow.pose(spec_source=spec_source() | {"files": {"../etc/passwd": ""}})
    with pytest.raises(ToolCallError, match="invalid file path"):
        await flow.pose(spec_source=spec_source() | {"files": {"/abs.lean": ""}})
    neg_id = (await flow.pose())["neg_id"]
    with pytest.raises(ToolCallError, match="package is .* over the 2000 cap"):
        await flow.propose(neg_id, package=package() | {"files": {"Dovetail/P.lean": "y" * 3000}})
    with pytest.raises(ToolCallError, match="text exceeds"):
        await flow("alice", "send_message", neg_id=neg_id, text="z" * 101)
    neg = await flow("alice", "get_negotiation", neg_id=neg_id)
    assert neg["state"] == "posed" and neg["round"] == 0 and neg["messages"] == []
    assert [e["kind"] for e in await flow.events("alice")] == ["posed"]


async def test_bad_arguments_are_refused(flow):
    neg_id = (await flow.pose())["neg_id"]
    with pytest.raises(ToolCallError, match="respond_days must be in"):
        await flow.propose(neg_id, respond_days=0)
    with pytest.raises(ToolCallError, match="seal_sha256 must be 64"):
        await flow.pose(seal_sha256="XYZ")
    with pytest.raises(ToolCallError):
        await flow.propose(neg_id, package={"files": {}})
    with pytest.raises(ToolCallError, match="unknown state"):
        await flow("alice", "list_negotiations", state="nope")
    with pytest.raises(ToolCallError, match="role must be one of"):
        await flow("alice", "list_negotiations", role="judge")


async def test_list_negotiations(flow, clock):
    first = (await flow.pose(title="First"))["neg_id"]
    clock.advance(minutes=1)
    second = (await flow.pose(title="Second"))["neg_id"]
    clock.advance(minutes=1)
    await flow.propose(first)
    await flow("carol", "pose_problem", provider="alice", title="Third", english="",
               spec_source=spec_source())
    mine = (await flow("alice", "list_negotiations"))["negotiations"]
    assert mine[-1]["neg_id"] == second
    assert {n["title"] for n in mine} == {"First", "Second", "Third"}
    row = next(n for n in mine if n["neg_id"] == first)
    assert set(row) == {"neg_id", "title", "state", "client", "provider", "deadline_at", "round",
                        "spec_version"}
    assert row["state"] == "proposed" and row["round"] == 1
    assert at(row["deadline_at"]) == clock.now() + timedelta(days=2)
    titles = lambda r: sorted(n["title"] for n in r["negotiations"])  # noqa: E731
    assert titles(await flow("alice", "list_negotiations", role="client")) == ["First", "Second"]
    assert titles(await flow("alice", "list_negotiations", role="provider")) == ["Third"]
    assert titles(await flow("alice", "list_negotiations", state="posed")) == ["Second", "Third"]
    assert titles(await flow("bob", "list_negotiations")) == ["First", "Second"]
    assert titles(await flow("dave", "list_negotiations")) == []
