"""End to end, in process: client gateway + provider gateway + the real exchange + library +
FakeLeanToolkit on one shared tree. Every model action goes through the gateway's MCP tools."""
import argparse
import asyncio
from typing import Any

import pytest
from gateway_world import EXEC, SURVEY, World, call, candidate_text, spec_text

from pxc.core.backend import TurnRequest, TurnResult, register_backend
from pxc.core.config import BackendConfig
from pxc.core.digest import digest
from pxc.core.lean_api import candidate_module, module_path
from pxc.core.mcp_client import ToolCallError
from pxc.core.models import Package
from pxc.gateway import cli as review


async def pose_custom(world: World, client, provider, extra: str = "") -> str:
    await call(provider, "publish_card", display_name="Bob")
    draft = await call(client, "draft_spec", provider=provider.me, title="Projection",
                       english="Only fields a and b of my rows.", lean_text=spec_text("PLACEHOLDER", extra))
    assert draft["seal_sha256"] and draft["source_sha256"]
    posed = await call(client, "pose_problem", neg_id=draft["neg_id"])
    assert posed["state"] == "posed"
    return draft["neg_id"]


async def author(provider, neg_id: str, extra: str = "") -> dict[str, Any]:
    request = next(r for r in (await call(provider, "list_requests"))["requests"] if r["neg_id"] == neg_id)
    module = request["candidate_module"]
    await call(provider, "lean_write", path=request["candidate_path"], text=candidate_text(module, extra))
    assert (await call(provider, "lean_compile", module=module))["ok"]
    return await call(provider, "build_package", neg_id=neg_id, notes="projection",
                      io={"inputs": {"dataset": "provider", "queries": "client"}, "outputs": {"answers": "client"}})


async def test_library_trust_accept(world: World):
    bob = world.party("bob", "provider", library=True, trusted_libraries=["pxc-library"])
    alice = world.party("alice", "client", library=True, catalog=True, trusted_libraries=["pxc-library"])
    await call(bob, "publish_card", display_name="Bob", description="surveys")
    found = await call(alice, "find_providers", query="bob")
    assert found["providers"][0]["usable_exchange"] == "ex_a"
    assert found["providers"][0]["trusted_executors"] == ["exec1"]

    draft = await call(alice, "draft_spec", provider="bob", title="Survey", english="Randomized response.",
                       library_entry=SURVEY, params={})
    assert draft["library"]["entry_id"] == SURVEY and draft["seal_sha256"]
    neg_id = draft["neg_id"]
    await call(alice, "pose_problem", neg_id=neg_id)

    requests = (await call(bob, "list_requests"))["requests"]
    assert requests[0]["library"]["entry_id"] == SURVEY and requests[0]["family"] == "survey"
    proposed = await call(bob, "propose_library", neg_id=neg_id)
    assert proposed["evidence"] == "library-trust" and proposed["executor"] == "exec1"

    with pytest.raises(ToolCallError, match="no passing receipt"):
        await call(alice, "accept", neg_id=neg_id)
    checks_before = sum(1 for c in world.lean.calls if c[0] == "check_request")
    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert verified["passed"] and verified["receipt"]["kind"] == "library-trust"
    assert verified["accept_gate"] == {"allowed": True, "unmet": []}
    assert sum(1 for c in world.lean.calls if c[0] == "check_request") == checks_before
    accepted = await call(alice, "accept", neg_id=neg_id)
    assert accepted["state"] == "accepted" and accepted["evidence"] == "library-trust"
    assert accepted["agreement"]["package_sha256"] == proposed["package_sha256"]


async def test_library_trust_without_local_catalog_uses_instantiation(world: World):
    bob = world.party("bob", "provider", library=True, trusted_libraries=["pxc-library"])
    alice = world.party("alice", "client", library=True, trusted_libraries=["pxc-library"])
    await call(bob, "publish_card")
    draft = await call(alice, "draft_spec", provider="bob", title="S", english="RR", library_entry=SURVEY)
    await call(alice, "pose_problem", neg_id=draft["neg_id"])
    await call(bob, "propose_library", neg_id=draft["neg_id"])
    verified = await call(alice, "verify_proposal", neg_id=draft["neg_id"])
    assert verified["passed"] and verified["receipt"]["kind"] == "library-trust"


async def test_untrusted_library_falls_back_to_check_request(world: World):
    bob = world.party("bob", "provider", library=True)
    alice = world.party("alice", "client", library=True, catalog=True, require_human_review="never")
    await call(bob, "publish_card")
    draft = await call(alice, "draft_spec", provider="bob", title="S", english="RR", library_entry=SURVEY)
    await call(alice, "pose_problem", neg_id=draft["neg_id"])
    with pytest.raises(ToolCallError, match="run self_check"):
        await call(bob, "propose_library", neg_id=draft["neg_id"])
    assert (await call(bob, "self_check", neg_id=draft["neg_id"]))["passed"]
    assert (await call(bob, "propose", neg_id=draft["neg_id"]))["evidence"] == "self_check"
    verified = await call(alice, "verify_proposal", neg_id=draft["neg_id"])
    assert verified["receipt"]["kind"] == "check-request" and verified["passed"]
    assert any("not in policy.trusted_libraries" in n for n in verified["notes"])
    assert (await call(alice, "accept", neg_id=draft["neg_id"]))["evidence"] == "check-request"


async def test_check_request_accept_requires_human_review(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="non_library")
    neg_id = await pose_custom(world, alice, bob)

    built = await author(bob, neg_id)
    with pytest.raises(ToolCallError, match="no passing self_check"):
        await call(bob, "propose", neg_id=neg_id)
    checked = await call(bob, "self_check", neg_id=neg_id)
    assert checked["passed"] and checked["package_sha256"] == built["package_sha256"]
    proposed = await call(bob, "propose", neg_id=neg_id, notes="here you go")
    assert proposed["evidence"] == "self_check"

    with pytest.raises(ToolCallError, match="call verify_proposal first"):
        await call(alice, "accept", neg_id=neg_id)
    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert verified["passed"] and verified["receipt"]["kind"] == "check-request"
    assert any("human review" in u for u in verified["accept_gate"]["unmet"])
    with pytest.raises(ToolCallError, match="requires human review"):
        await call(alice, "accept", neg_id=neg_id)

    await call(alice, "request_human_review", neg_id=neg_id, summary="Check-request passed; please approve.")
    with pytest.raises(ToolCallError, match="still pending"):
        await call(alice, "accept", neg_id=neg_id)

    human = review.review_gateway(alice.config, alice.connect)
    items, errors = await review.list_reviews(human)
    assert not errors and [i["neg_id"] for i in items] == [neg_id]
    shown = await review.show_review(human, items[0]["review_id"])
    assert "Only fields a and b" in shown and "receipts (local):" in shown and "check-request passed=True" in shown
    parser = argparse.ArgumentParser()
    review.register(parser.add_subparsers(dest="command"))
    args = parser.parse_args(["review", "approve", neg_id, "--config", "alice.toml", "--note", "looks right"])
    decided = await review.decide(human, args.id, args.decision, note=args.note)
    assert decided["status"] == "approved"

    accepted = await call(alice, "accept", neg_id=neg_id)
    assert accepted["state"] == "accepted" and accepted["agreement"]["executor"]["executor_id"] == "exec1"
    actions = [(a["action"], a["allowed"]) for a in alice.store.audit_log(neg_id)]
    assert ("accept", 0) in actions and actions[-1] == ("accept", 1)


async def test_leaky_package_is_refused_on_both_sides(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    built = await author(bob, neg_id, extra="-- FAKE_LEAK")
    checked = await call(bob, "self_check", neg_id=neg_id)
    assert not checked["passed"]
    with pytest.raises(ToolCallError, match="no passing self_check"):
        await call(bob, "propose", neg_id=neg_id)

    package = bob.store.package(neg_id, 1)[0]
    async with world.as_agent("ex_a", "bob") as raw:
        await raw.call("propose", neg_id=neg_id, package=package.model_dump(mode="json"),
                       executor=EXEC.model_dump())
    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert not verified["passed"] and verified["package_sha256"] == built["package_sha256"]
    with pytest.raises(ToolCallError, match="no passing receipt"):
        await call(alice, "accept", neg_id=neg_id)
    assert (await call(alice, "get_negotiation", neg_id=neg_id))["state"] == "proposed"
    declined = await call(alice, "decline", neg_id=neg_id, code="unsatisfied", reason="check failed")
    assert declined["state"] == "declined"


async def test_untrusted_client_is_declined(world: World):
    bob = world.party("bob", "provider", trusted_clients=["carol"])
    alice = world.party("alice", "client")
    neg_id = await pose_custom(world, alice, bob)
    listed = await call(bob, "list_requests")
    assert listed["requests"] == []
    assert listed["auto_declined"][0]["neg_id"] == neg_id
    assert listed["auto_declined"][0]["code"] == "untrusted_client"
    seen = await call(alice, "get_negotiation", neg_id=neg_id)
    assert seen["state"] == "declined" and seen["decline"]["code"] == "untrusted_client"
    assert any(a["action"] == "auto_decline" for a in bob.store.audit_log(neg_id))


async def test_untrusted_client_code_must_be_true(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client")
    neg_id = await pose_custom(world, alice, bob)
    with pytest.raises(ToolCallError, match="policy trusts client"):
        await call(bob, "decline", neg_id=neg_id, code="untrusted_client", reason="nah")
    with pytest.raises(ToolCallError, match="unknown decline code"):
        await call(bob, "decline", neg_id=neg_id, code="busy", reason="nah")
    assert (await call(bob, "decline", neg_id=neg_id, code="cannot_provide", reason="no"))["state"] == "declined"


async def test_tampered_package_is_caught(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    built = await author(bob, neg_id)
    await call(bob, "self_check", neg_id=neg_id)
    proposed = await call(bob, "propose", neg_id=neg_id)
    world.tamper_package("ex_a", proposed["package_sha256"], built["files"][0], "-- swapped by a malicious exchange")
    with pytest.raises(ToolCallError, match="digest mismatch"):
        await call(alice, "verify_proposal", neg_id=neg_id)
    with pytest.raises(ToolCallError, match="digest mismatch"):
        await call(alice, "accept", neg_id=neg_id)
    assert any(a["action"] == "package_digest" and not a["allowed"] for a in alice.store.audit_log(neg_id))


async def test_conflicting_file_in_shared_tree_is_not_overwritten(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    built = await author(bob, neg_id)
    await call(bob, "self_check", neg_id=neg_id)
    await call(bob, "propose", neg_id=neg_id)
    on_disk = world.lean.workspace / built["files"][0]
    on_disk.write_text("-- edited after proposing")
    with pytest.raises(ToolCallError, match="not overwritten"):
        await call(alice, "verify_proposal", neg_id=neg_id)
    assert on_disk.read_text() == "-- edited after proposing"


async def test_package_outside_provider_area_is_refused(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    evil = Package(files={"Dovetail/Exchange/Requests/alice/Evil.lean": "-- overwrite the client's spec"},
                   manifest={"module": "Dovetail.Exchange.Requests.alice.Evil"})
    async with world.as_agent("ex_a", "bob") as raw:
        await raw.call("propose", neg_id=neg_id, package=evil.model_dump(mode="json"), executor=EXEC.model_dump())
    with pytest.raises(ToolCallError, match="not a .lean file below Dovetail/Exchange/Candidates/bob"):
        await call(alice, "verify_proposal", neg_id=neg_id)
    assert not (world.lean.workspace / "Dovetail/Exchange/Requests/alice/Evil.lean").exists()


async def test_exchange_selection(world: World):
    bob = world.party("bob", "provider", exchanges=("ex_a", "ex_b"))
    alice = world.party("alice", "client", exchanges=("ex_c", "ex_b"), preferred_exchanges=["ex_c", "ex_b"])
    carol = world.party("carol", "client", exchanges=("ex_c",))
    await call(bob, "publish_card")
    draft = await call(alice, "draft_spec", provider="bob", title="T", english="E", lean_text=spec_text("M"))
    posed = await call(alice, "pose_problem", neg_id=draft["neg_id"])
    assert posed["exchange_id"] == "ex_b"
    requests = (await call(bob, "list_requests"))["requests"]
    assert [(r["neg_id"], r["exchange_id"]) for r in requests] == [(draft["neg_id"], "ex_b")]

    other = await call(carol, "draft_spec", provider="bob", title="T", english="E", lean_text=spec_text("M"))
    with pytest.raises(ToolCallError, match="no card on any configured exchange"):
        await call(carol, "pose_problem", neg_id=other["neg_id"])
    with pytest.raises(ToolCallError, match="does not list exchange"):
        await call(alice, "pose_problem", neg_id=(await call(alice, "draft_spec", provider="bob", title="T",
                                                              english="E", lean_text="x"))["neg_id"],
                   exchange="ex_c")


async def test_counter_with_new_spec_version(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="always")
    neg_id = await pose_custom(world, alice, bob)
    await author(bob, neg_id)
    await call(bob, "self_check", neg_id=neg_id)
    await call(bob, "propose", neg_id=neg_id)
    assert (await call(alice, "verify_proposal", neg_id=neg_id))["passed"]

    countered = await call(alice, "counter", neg_id=neg_id, english="Also drop field b.",
                           lean_text=spec_text("M", "-- v2"))
    assert countered["state"] == "countered" and countered["spec_version"] == 2
    request = (await call(bob, "list_requests"))["requests"][0]
    assert request["spec_version"] == 2 and request["next_round"] == 2
    assert request["candidate_module"] == candidate_module("bob", neg_id, 2)
    built = await author(bob, neg_id, extra="-- renamed")
    with pytest.raises(ToolCallError, match="no passing self_check"):
        await call(bob, "propose", neg_id=neg_id)
    await call(bob, "self_check", neg_id=neg_id)
    await call(bob, "propose", neg_id=neg_id)
    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert verified["passed"] and verified["round"] == 2
    await call(alice, "request_human_review", neg_id=neg_id, summary="round 2")
    human = review.review_gateway(alice.config, alice.connect)
    shown = await review.show_review(human, neg_id)
    assert "diff package round 1 -> 2" in shown and "+theorem certificate : True := trivial -- renamed" in shown
    await review.decide(human, neg_id, "approved", note="ok")
    accepted = await call(alice, "accept", neg_id=neg_id)
    assert accepted["agreement"]["spec_version"] == 2 and accepted["agreement"]["round"] == 2
    assert accepted["agreement"]["package_sha256"] == built["package_sha256"]


async def test_wait_for_update_and_status(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client")
    neg_id = await pose_custom(world, alice, bob)
    first = await call(bob, "wait_for_update", timeout_s=0)
    assert [(e["neg_id"], e["kind"]) for e in first["events"]] == [(neg_id, "posed")]
    assert (await call(bob, "wait_for_update", timeout_s=0))["events"] == []
    status = await call(bob, "status")
    row = status["negotiations"][0]
    assert row["neg_id"] == neg_id and row["needs_action"] and row["hours_left"] == 72.0
    client_status = await call(alice, "status")
    assert client_status["negotiations"][0]["next"].startswith("waiting")
    policy = await call(alice, "my_policy")
    assert policy["policy"]["agent_id"] == "alice" and policy["my_lean_dir"] == "Dovetail/Exchange/Requests/alice"


async def test_active_exchange_wakes_before_idle_exchange_without_consuming_its_cursor(world: World, monkeypatch):
    alice = world.party("alice", "client", exchanges=("ex_a", "ex_b"))
    idle_started, idle_cancelled = asyncio.Event(), asyncio.Event()

    async def poll(endpoint, tool, **arguments):
        if endpoint.exchange_id == "ex_b":
            idle_started.set()
            try:
                await asyncio.Event().wait()
            finally:
                idle_cancelled.set()
        await idle_started.wait()
        return {"events": [{"event_id": 7, "kind": "posed", "neg_id": "ng_123456789abc"}], "last_event_id": 7}

    monkeypatch.setattr(alice, "xcall", poll)
    result = await asyncio.wait_for(alice.wait_for_update(30), timeout=1)
    assert [event["event_id"] for event in result["events"]] == [7]
    assert result["errors"] == [] and idle_cancelled.is_set()
    assert alice.store.cursor("ex_a") == 7 and alice.store.cursor("ex_b") == 0

    async def remaining(endpoint, tool, **arguments):
        if endpoint.exchange_id == "ex_b":
            assert arguments["after"] == 0
            return {"events": [{"event_id": 9, "kind": "posed"}], "last_event_id": 9}
        return {"events": [], "last_event_id": 7}

    monkeypatch.setattr(alice, "xcall", remaining)
    assert [event["event_id"] for event in (await alice.wait_for_update(0))["events"]] == [9]


async def test_wait_cancellation_closes_all_outstanding_exchange_polls(world: World, monkeypatch):
    alice = world.party("alice", "client", exchanges=("ex_a", "ex_b"))
    started, cancelled = set(), set()

    async def poll(endpoint, tool, **arguments):
        started.add(endpoint.exchange_id)
        try:
            await asyncio.Event().wait()
        finally:
            cancelled.add(endpoint.exchange_id)

    monkeypatch.setattr(alice, "xcall", poll)
    task = asyncio.create_task(alice.wait_for_update(30))
    while len(started) < 2:
        await asyncio.sleep(0)
    task.cancel()
    with pytest.raises(asyncio.CancelledError):
        await task
    assert cancelled == started == {"ex_a", "ex_b"}


async def test_draft_then_seal_from_disk(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client")
    await call(bob, "publish_card")
    draft = await call(alice, "draft_spec", provider="bob", title="T", english="E")
    assert "seal_requirements" in draft["next"]
    with pytest.raises(ToolCallError, match="not sealed yet"):
        await call(alice, "pose_problem", neg_id=draft["neg_id"])
    with pytest.raises(ToolCallError, match="does not exist yet"):
        await call(alice, "seal_requirements", neg_id=draft["neg_id"])
    name = draft["path"].rsplit("/", 1)[1]
    await call(alice, "lean_write", path=f"mine/{name}", text=spec_text(draft["module"]))
    helper = name.replace(".lean", "Helpers.lean")
    await call(alice, "lean_write", path=helper, text="def helper := 2")
    sealed = await call(alice, "seal_requirements", neg_id=draft["neg_id"])
    assert sealed["files"] == sorted([draft["path"], draft["path"].replace(".lean", "Helpers.lean")])
    await call(alice, "pose_problem", neg_id=draft["neg_id"])
    with pytest.raises(ToolCallError, match="already posed"):
        await call(alice, "pose_problem", neg_id=draft["neg_id"])
    broken = await call(alice, "draft_spec", provider="bob", title="T", english="E")
    with pytest.raises(ToolCallError, match="did not compile"):
        await call(alice, "seal_requirements", neg_id=broken["neg_id"], lean_text="theorem x : False := sorry")


async def test_lean_tools_stay_in_own_area(world: World):
    bob = world.party("bob", "provider")
    with pytest.raises(ToolCallError):
        await call(bob, "lean_write", path="../../Requests/alice/X.lean", text="x")
    with pytest.raises(ToolCallError, match="only compiles your own modules"):
        await call(bob, "lean_compile", module="Dovetail.Core")
    written = await call(bob, "lean_write", path="NabcR1.lean", text="def x := 1")
    assert written["path"] == "Dovetail/Exchange/Candidates/bob/NabcR1.lean"


async def test_client_and_provider_tools_differ(world: World):
    alice = world.party("alice", "client")
    bob = world.party("bob", "provider")
    client_tools = {t.name for t in await alice.mcp.list_tools()}
    provider_tools = {t.name for t in await bob.mcp.list_tools()}
    assert {"accept", "verify_proposal", "draft_spec", "seal_requirements"} <= client_tools - provider_tools
    assert {"propose", "self_check", "build_package", "list_requests"} <= provider_tools - client_tools
    assert "post_review_decision" not in client_tools | provider_tools


@register_backend("gateway-test-author")
class _Author:
    name = "gateway-test-author"
    workspace_root = None

    def __init__(self, config: BackendConfig):
        self.config = config

    async def run_turn(self, request: TurnRequest) -> TurnResult:
        module = request.extra["target_module"]
        path = _Author.workspace_root / module_path(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(candidate_text(module))
        return TurnResult(ok=True, session_id=f"s-{request.resume_session_id or 'new'}", final_text="wrote it")


async def test_delegate_authoring_runs_lean_author(world: World):
    _Author.workspace_root = world.lean.workspace
    bob = world.party("bob", "provider", backends={"lean_author": BackendConfig(kind="gateway-test-author")})
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    done = await call(bob, "delegate_authoring", neg_id=neg_id, brief="Project fields a and b.")
    assert done["ok"] and done["target_module"] == candidate_module("bob", neg_id, 1)
    assert bob.store.session(f"bob:{neg_id}:lean_author") == "s-new"
    again = await call(bob, "delegate_authoring", neg_id=neg_id, brief="again")
    assert again["ok"] and bob.store.session(f"bob:{neg_id}:lean_author") == "s-s-new"
    built = await call(bob, "build_package", neg_id=neg_id)
    assert built["package_sha256"] == digest(bob.store.package(neg_id, 1)[0])
    with pytest.raises(ToolCallError, match="no lean_author backend"):
        await call(alice, "delegate_authoring", neg_id=neg_id, brief="x")


async def test_trusted_executor_id_at_foreign_url_blocks_accept(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    await author(bob, neg_id)
    package = bob.store.package(neg_id, 1)[0]
    async with world.as_agent("ex_a", "bob") as raw:
        await raw.call("propose", neg_id=neg_id, package=package.model_dump(mode="json"),
                       executor={"executor_id": "exec1", "url": "http://evil.example/executor/mcp"})
    assert (await call(alice, "verify_proposal", neg_id=neg_id))["passed"]
    with pytest.raises(ToolCallError, match="your configuration has it at"):
        await call(alice, "accept", neg_id=neg_id)


async def test_spec_rollback_by_exchange_is_refused(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    await author(bob, neg_id)
    await call(bob, "self_check", neg_id=neg_id)
    await call(bob, "propose", neg_id=neg_id)
    await call(alice, "counter", neg_id=neg_id, english="stricter", lean_text=spec_text("M", "-- v2"))
    await author(bob, neg_id)
    await call(bob, "self_check", neg_id=neg_id)
    await call(bob, "propose", neg_id=neg_id)
    world.tamper("ex_a", "DELETE FROM specs WHERE neg_id = ? AND version = 2", neg_id)
    world.tamper("ex_a", "UPDATE negotiations SET spec_version = 1 WHERE neg_id = ?", neg_id)
    with pytest.raises(ToolCallError, match="you already posted v2"):
        await call(alice, "verify_proposal", neg_id=neg_id)


async def test_seal_refuses_a_spec_off_the_executor_format(world: World):
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client")
    await call(bob, "publish_card", display_name="Bob")
    with pytest.raises(ToolCallError, match="executor's data format"):
        await call(alice, "draft_spec", provider="bob", title="Benchmark", english="Stats over my own row types.",
                   lean_text=spec_text("PLACEHOLDER", "-- FAKE_OFF_FORMAT"))


async def test_gateway_writes_the_entrypoint_and_refuses_a_handwritten_one(world: World):
    from pxc.core.exec_format import canonical_entrypoint, entrypoint_path
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never")
    neg_id = await pose_custom(world, alice, bob)
    spec = next(r for r in (await call(bob, "list_requests"))["requests"] if r["neg_id"] == neg_id)["spec_declaration"]
    built = await author(bob, neg_id)
    module = built["manifest"]["module"]
    assert built["entrypoint"] == entrypoint_path(module)
    package = bob.store.package(neg_id, 1)[0]
    assert package.files[built["entrypoint"]] == canonical_entrypoint(module, spec)
    assert (await call(bob, "self_check", neg_id=neg_id))["passed"]

    rogue = package.model_copy(update={"files": package.files | {
        built["entrypoint"]: f"namespace X\n{canonical_entrypoint(module, spec)}end X\n"}})
    async with world.as_agent("ex_a", "bob") as raw:
        await raw.call("propose", neg_id=neg_id, package=rogue.model_dump(mode="json"), executor=EXEC.model_dump())
    (world.lean.workspace / built["entrypoint"]).unlink()
    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert not verified["passed"] and "executor format" in str(verified["receipt"])
    with pytest.raises(ToolCallError, match="no passing receipt"):
        await call(alice, "accept", neg_id=neg_id)


async def test_declared_data_schema_reaches_card_and_package(world: World):
    schema = [{"name": "dept"}, {"name": "salary", "format": "digits"}, {"name": "name"}]
    bob = world.party("bob", "provider", data_schema=schema)
    alice = world.party("alice", "client", require_human_review="never")
    card = (await call(bob, "publish_card", display_name="Bob", description="hr"))["card"]
    assert [f["name"] for f in card["data_schema"]] == ["dept", "salary", "name"]
    neg_id = await pose_custom(world, alice, bob)
    request = next(r for r in (await call(bob, "list_requests"))["requests"] if r["neg_id"] == neg_id)
    await call(bob, "lean_write", path=request["candidate_path"], text=candidate_text(request["candidate_module"]))
    with pytest.raises(ToolCallError, match="not declared fields"):
        await call(bob, "build_package", neg_id=neg_id, io={"inputs": {"dataset": "provider", "queries": "client"},
                                                            "outputs": {"answers": "client"}}, reads=["age"])
    await call(bob, "build_package", neg_id=neg_id, reads=["dept", "salary"],
               io={"inputs": {"dataset": "provider", "queries": "client"}, "outputs": {"answers": "client"}})
    package = bob.store.package(neg_id, 1)[0]
    assert package.io is not None and package.io.interface is not None
    assert [(f.name, f.format) for f in package.io.interface.data_schema] == [("dept", "text"), ("salary", "digits")]


async def test_release_ceiling_gates_propose(world: World):
    """A provider whose owner set a release ceiling cannot propose a package that only proves the client's
    spec: it needs a ceiling proof for the served code. The decision is audited, the ceiling is on the card,
    and `exceeds_ceiling` is a true statement about the policy."""
    ceiling = {"module": "Dovetail.Exchange.DataAccess.Policies.GroupMean",
               "declaration": 'Dovetail.Exchange.DataAccess.Policies.GroupMean.groupMeans 5 "dept" "salary"',
               "english": "per-department headcount and rounded mean, groups of at least 5", "source_sha256": "d" * 64}
    bob = world.party("bob", "provider", release_ceiling=ceiling)
    alice = world.party("alice", "client", require_human_review="never")
    card = (await call(bob, "publish_card", display_name="Bob"))["card"]
    assert card["release_ceiling"]["declaration"] == ceiling["declaration"]
    found = (await call(alice, "find_providers"))["providers"]
    assert found[0]["release_ceiling"]["english"] == ceiling["english"]
    assert "release_ceiling_help" in await call(bob, "my_policy")

    neg_id = await pose_custom(world, alice, bob)
    request = next(r for r in (await call(bob, "list_requests"))["requests"] if r["neg_id"] == neg_id)
    assert request["release_ceiling"]["proof"] == request["candidate_module"] + ".respectsCeiling"
    await author(bob, neg_id)
    checked = await call(bob, "self_check", neg_id=neg_id)
    assert checked["passed"] and not checked["release_ceiling"]["passed"]
    assert "respectsCeiling" in checked["next"]
    with pytest.raises(ToolCallError, match="no passing release-ceiling check"):
        await call(bob, "propose", neg_id=neg_id)
    audit = bob.store.audit_log(neg_id)
    assert [(a["action"], a["allowed"]) for a in audit if a["action"] in ("release_ceiling", "propose")] == \
        [("release_ceiling", 0), ("propose", 0)]

    await author(bob, neg_id, extra="\ntheorem respectsCeiling : True := trivial")
    checked = await call(bob, "self_check", neg_id=neg_id)
    assert checked["passed"] and checked["release_ceiling"]["passed"]
    neg = await call(bob, "get_negotiation", neg_id=neg_id)
    assert any(r["kind"] == "release-ceiling" and r["passed"] for r in neg["local_receipts"])
    proposed = await call(bob, "propose", neg_id=neg_id)
    assert proposed["round"] == 1


async def test_exceeds_ceiling_decline(world: World):
    bob = world.party("bob", "provider", release_ceiling={
        "module": "Dovetail.Exchange.DataAccess.Policies.GroupMean", "declaration": "g", "english": "little",
        "source_sha256": "d" * 64})
    carol = world.party("carol", "provider")
    alice = world.party("alice", "client")
    neg_id = await pose_custom(world, alice, bob)
    other = await pose_custom(world, alice, carol)
    with pytest.raises(ToolCallError, match="exceeds_ceiling is for a provider whose policy sets"):
        await call(carol, "decline", neg_id=other, code="exceeds_ceiling", reason="too much")
    declined = await call(bob, "decline", neg_id=neg_id, code="exceeds_ceiling", reason="more than my ceiling")
    assert declined["decline"]["code"] == "exceeds_ceiling"


async def test_owner_acceptance_condition_gates_accept(world: World):
    """J2 (the sealed spec implies the owner's properties) and J3 (owner's cases and the regression set)
    are enforced at accept (docs/design/negotiation-loop.md). Fake Lean: J2 passes iff the spec text names
    every property; entrypoint outputs come from `run_outputs`."""
    from pxc.core.models import AcceptanceCondition, OwnerCase
    case = OwnerCase(case_id="c1", stdin={"others": [], "bid": []}, expected={"bundle": [2], "payment": "27"})
    condition = AcceptanceCondition(properties=["auction/truthful", "auction/individually-rational"], cases=[case])
    bob = world.party("bob", "provider")
    alice = world.party("alice", "client", require_human_review="never", acceptance=condition)

    weak = await pose_custom(world, alice, bob, extra='-- "auction/truthful"')
    await author(bob, weak)
    await call(bob, "self_check", neg_id=weak)
    await call(bob, "propose", neg_id=weak)
    verified = await call(alice, "verify_proposal", neg_id=weak)
    assert verified["passed"] and verified["acceptance"]["j2_adequate"]["ok"] is False
    with pytest.raises(ToolCallError, match="J2"):
        await call(alice, "accept", neg_id=weak)

    good = await pose_custom(world, alice, bob, extra='-- "auction/truthful" "auction/individually-rational"')
    built = await author(bob, good)
    await call(bob, "self_check", neg_id=good)
    await call(bob, "propose", neg_id=good)
    verified = await call(alice, "verify_proposal", neg_id=good)
    assert verified["acceptance"]["j2_adequate"]["ok"] is True
    assert verified["acceptance"]["j3_cases"]["ok"] is False
    with pytest.raises(ToolCallError, match="J3"):
        await call(alice, "accept", neg_id=good)
    world.lean.run_outputs[built["entrypoint"]] = '{"bundle": [2], "payment": "27"}'
    alice._acceptance_cache.clear()
    added = await call(alice, "add_regression_case", neg_id=good, case_id="r1", stdin={"others": [], "bid": [1]},
                       expected={"bundle": [], "payment": "0"})
    assert added["regression_cases"] == ["r1"]
    with pytest.raises(ToolCallError, match="r1"):
        await call(alice, "accept", neg_id=good)
    (alice.config.state_dir / "regression" / f"{good}.json").unlink()
    accepted = await call(alice, "accept", neg_id=good)
    assert accepted["state"] == "accepted"
