import pytest
from exchange_helpers import package

from pxc.core.mcp_client import ToolCallError


async def test_unauthenticated_calls_are_refused(flow):
    for tool, arguments in [("whoami", {}), ("list_providers", {}), ("list_negotiations", {}),
                            ("wait_events", {"timeout_s": 0})]:
        with pytest.raises(ToolCallError, match="unauthenticated"):
            await flow(None, tool, **arguments)


async def test_register_provider_only_for_yourself(flow):
    with pytest.raises(ToolCallError, match="must be the caller"):
        await flow("mallory", "register_provider", card={"agent_id": "bob"})


async def test_roles_are_enforced(flow):
    neg_id = (await flow.pose())["neg_id"]
    with pytest.raises(ToolCallError, match="the client cannot propose"):
        await flow("alice", "propose", neg_id=neg_id, package=package())
    proposed = await flow.propose(neg_id)
    accept = {"neg_id": neg_id, "round": 1, "package_sha256": proposed["package_sha256"]}
    with pytest.raises(ToolCallError, match="the provider cannot accept"):
        await flow("bob", "accept", **accept)
    with pytest.raises(ToolCallError, match="the provider cannot counter"):
        await flow("bob", "counter", neg_id=neg_id, english="no")
    with pytest.raises(ToolCallError, match="provider cannot decline in state proposed"):
        await flow("bob", "decline", neg_id=neg_id, code="other", reason="")
    with pytest.raises(ToolCallError, match="provider cannot request_review in state proposed"):
        await flow("bob", "request_human_review", neg_id=neg_id, summary="")
    with pytest.raises(ToolCallError, match="only the agreement's executor"):
        await flow("bob", "report_execution", neg_id=neg_id, status="completed", summary="")
    assert (await flow("alice", "get_negotiation", neg_id=neg_id))["state"] == "proposed"


async def test_third_party_sees_nothing(flow):
    neg_id = (await flow.pose())["neg_id"]
    proposed = await flow.propose(neg_id)
    calls = [
        ("get_negotiation", {}), ("fetch_spec", {}), ("fetch_package", {}),
        ("send_message", {"text": "hi"}), ("withdraw", {"reason": "x"}),
        ("decline", {"code": "other", "reason": "x"}), ("counter", {"english": "x"}),
        ("accept", {"round": 1, "package_sha256": proposed["package_sha256"]}),
        ("propose", {"package": package("r2")}), ("request_human_review", {"summary": "x"}),
        ("report_execution", {"status": "completed", "summary": "x"}),
    ]
    for tool, arguments in calls:
        with pytest.raises(ToolCallError, match=f"no negotiation '{neg_id}' visible to carol"):
            await flow("carol", tool, neg_id=neg_id, **arguments)
    with pytest.raises(ToolCallError, match="visible to carol"):
        await flow("carol", "get_negotiation", neg_id="ng_000000000000")
    assert (await flow("carol", "list_negotiations"))["negotiations"] == []
    assert await flow.events("carol") == []
    assert len(await flow.events("bob")) == 2


async def test_executor_reads_only_after_acceptance(flow):
    neg_id = (await flow.pose())["neg_id"]
    proposed = await flow.propose(neg_id)
    for tool in ("get_negotiation", "fetch_package"):
        with pytest.raises(ToolCallError, match="visible to exe"):
            await flow("exe", tool, neg_id=neg_id)
    with pytest.raises(ToolCallError, match="visible to exe"):
        await flow("exe", "report_execution", neg_id=neg_id, status="executing", summary="")
    assert await flow.events("exe") == []

    await flow.accept(neg_id, proposed)
    assert (await flow("exe", "get_negotiation", neg_id=neg_id))["state"] == "accepted"
    assert (await flow("exe", "fetch_package", neg_id=neg_id))["package_sha256"] == proposed["package_sha256"]
    assert [e["kind"] for e in await flow.events("exe")] == ["posed", "proposed", "accepted"]
    assert [n["neg_id"] for n in (await flow("exe", "list_negotiations", role="executor"))["negotiations"]] \
        == [neg_id]
    with pytest.raises(ToolCallError, match="visible to exe"):
        await flow("exe", "fetch_spec", neg_id=neg_id)
    for tool, arguments in [("send_message", {"text": "x"}), ("withdraw", {"reason": "x"})]:
        with pytest.raises(ToolCallError, match="visible to exe"):
            await flow("exe", tool, neg_id=neg_id, **arguments)
    with pytest.raises(ToolCallError, match="visible to other_exe"):
        await flow("other_exe", "report_execution", neg_id=neg_id, status="executing", summary="")
    with pytest.raises(ToolCallError, match="only the agreement's executor"):
        await flow("alice", "report_execution", neg_id=neg_id, status="completed", summary="")
    assert (await flow("exe", "report_execution", neg_id=neg_id, status="completed",
                       summary="ok"))["state"] == "completed"


async def test_no_executor_means_nobody_reports(flow):
    neg_id = (await flow.pose())["neg_id"]
    await flow.accept(neg_id, await flow.propose(neg_id, executor=None))
    for agent in ("exe", "bob"):
        with pytest.raises(ToolCallError):
            await flow(agent, "report_execution", neg_id=neg_id, status="completed", summary="")
