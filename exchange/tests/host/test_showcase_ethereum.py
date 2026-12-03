"""Live participants own protocol decisions; their shared room only supplies authenticated transport."""
from __future__ import annotations

import json
import os
from pathlib import Path
from types import SimpleNamespace

import pytest

from pxc.core.config import PROJECT_ROOT
from pxc.dovetail.errors import DovetailError
from pxc.dovetail.service import Service
from pxc.host import showcase_ethereum as ethereum
from pxc.host.showcase_terminal import prepare
from pxc.viewer import data, terminals
from pxc.viewer.ethereum import explorer
from pxc.viewer.live import observer
from pxc.viewer.server import Viewer


@pytest.fixture
def world(tmp_path):
    root = tmp_path / "ethereum"
    ethereum.initialize(SimpleNamespace(dir=root, workspace=PROJECT_ROOT.parent, mode="ethereum", backend="codex",
                                       lean="real", model=None, task=None, accept_demo_assumptions=True))
    return root


def test_setup_creates_three_separate_wallets_without_protocol_approvals_or_deployments(world):
    config = ethereum.read(world)
    assert len(set(config["accounts"].values())) == 3
    assert not (world / "runtime.json").exists()
    for actor in ethereum.ACTORS:
        node = Service(world / "nodes" / actor, actor)
        try:
            for table in ("projects", "records", "jobs", "deployments", "ethereum_transactions"):
                assert node.store.db.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0] == 0
        finally:
            node.close()


def test_room_preserves_sender_identity_recipient_scope_and_cursor(world):
    private = ethereum.send(world, "alice", "bob", "Inspect this proposal", {"spec": "example"})
    public = ethereum.send(world, "carol", "all", "Ready to discuss", {})
    assert [m["sequence"] for m in ethereum.messages(world, "bob", 0)["messages"]] == [private["sequence"], public["sequence"]]
    assert [m["sender"] for m in ethereum.messages(world, "carol", 0)["messages"]] == ["carol"]
    assert not ethereum.messages(world, "bob", public["sequence"])["messages"]
    with pytest.raises(DovetailError, match="participant"):
        ethereum.send(world, "mallory", "all", "pretend to be alice", {})


def test_cache_selection_follows_reachable_imports_and_refuses_the_whole_library(tmp_path):
    (tmp_path / "Audit.lean").write_text("import Proof\n-- import Mathlib\n")
    (tmp_path / "Proof.lean").write_text("/- import Mathlib -/\npublic import Mathlib.Data.Nat.Basic\nimport Audit\n")
    (tmp_path / "Unused.lean").write_text("import Mathlib\n")
    assert ethereum.cache_modules([tmp_path], ["Audit"]) == ["Mathlib.Data.Nat.Basic"]
    with pytest.raises(DovetailError, match="whole library"):
        ethereum.cache_modules([tmp_path], ["Unused"])
    with pytest.raises(DovetailError, match="source is missing"):
        ethereum.cache_modules([tmp_path], ["Missing"])


def test_terminal_tools_cannot_operate_another_identity_or_bypass_profile_and_chain(world, monkeypatch):
    monkeypatch.setattr(ethereum, "fingerprint", lambda _: "source")
    for name in ("auth.issue", "evm.fund", "demo.advance", "wallet.create", "node.stop"):
        with pytest.raises(DovetailError, match="own participant"):
            ethereum.invoke(world, "alice", name, {}, "source")
    with pytest.raises(DovetailError, match="Restart"):
        ethereum.invoke(world, "alice", "profiles.show", {"profile": ethereum.PROFILE}, "old-source")
    (world / "runtime.json").write_text(json.dumps({"chain": {"rpc_url": "http://127.0.0.1:12345"}}))
    config = ethereum.read(world)
    with pytest.raises(DovetailError, match="roster"):
        ethereum.invoke(world, "alice", "project.create", {"profile": "ethereum-ballot-v1"}, "source")
    with pytest.raises(DovetailError, match="funded local chain"):
        ethereum.invoke(world, "alice", "project.create", {"profile": ethereum.PROFILE, "participants": config["participants"],
                        "parameters": {"chain_id": 1}}, "source")


def test_three_stock_terminal_prompts_and_isolated_scoped_gateways(world, tmp_path, monkeypatch):
    auth = tmp_path / "login.json"
    auth.write_text('{"fixture":true}')
    monkeypatch.setenv("PXC_CODEX_AUTH_JSON", str(auth))
    monkeypatch.setattr("shutil.which", lambda _: "/usr/bin/true")
    config = prepare(world, Path("/usr/bin/true"))
    assert config["viewer_port"] > 0
    tokens = []
    for actor in ethereum.ACTORS:
        state = world / "terminals" / actor
        prompt = (state / "workspace/PROMPT.md").read_text()
        assert f"You are {actor}" in prompt
        assert "candidate.build" in prompt and "ethereum.plan-attest" in prompt and "wait_for_update" in prompt
        assert not (state / "workspace/nodes").exists()
        tokens.append((state / "gateway.token").read_text())
    assert len(set(tokens)) == 3


def test_single_world_viewer_exposes_room_and_sessions_without_private_wallet_files(world):
    ethereum.send(world, "alice", "all", "A public proposal", {})
    assert data.find_runs(world) == [world]
    view = Viewer(world, audience=True)
    assert view.run_dir(world.name) == world
    loaded = data.load_run(world, audience=True)
    assert loaded["ethereum"]["messages"][0]["text"] == "A public proposal"
    assert all(not actor["projects"] for actor in loaded["ethereum"]["participants"])
    assert explorer(world)["state"] == "not-started"
    with pytest.raises(FileNotFoundError):
        data.read_transcript(world, str(world / "showcase.json"))
    with observer(world, 0) as address:
        assert address["url"].startswith("http://127.0.0.1:")


def test_codex_transcripts_exclude_account_metadata_and_refuse_login_files(world):
    base = world / "terminals/alice/codex"
    (base / "sessions").mkdir(parents=True)
    (base / "auth.json").write_text('{"secret":"must not appear"}')
    records = [{"type": "session_meta", "payload": {"creator_account_id": "private-account"}},
               {"type": "response_item", "payload": {"type": "message", "role": "assistant", "content": [{"text": "Checking my release"}]}},
               {"type": "response_item", "payload": {"type": "reasoning", "encrypted_content": "private"}},
               {"type": "response_item", "payload": {"type": "function_call", "name": "call_tool", "arguments": "{}", "call_id": "one"}}]
    log = base / "sessions/live.jsonl"
    log.write_text("\n".join(json.dumps(record) for record in records) + "\n")
    (base / "sessions/escape.jsonl").symlink_to(base / "auth.json")
    entries = terminals.sessions(world)
    assert len(entries) == 1
    result = terminals.transcript(world, entries[0]["path"])
    assert [event["kind"] for event in result["events"]] == ["assistant", "tool"]
    assert "private-account" not in json.dumps(result) and "encrypted" not in json.dumps(result)
    for path in ("terminals/alice/codex/auth.json", "terminals/alice/codex/sessions/escape.jsonl"):
        with pytest.raises(FileNotFoundError):
            terminals.transcript(world, path)


@pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1", reason="requires the pinned Anvil runtime")
@pytest.mark.asyncio
async def test_live_room_mcp_starts_real_transports_but_leaves_approvals_to_agents(world):
    from pxc.core.mcp_client import McpClient

    with ethereum.infrastructure(world):
        service = Service(world / "nodes/alice", "alice")
        try:
            assert ethereum.ALLOWED <= service.tools.keys()
        finally:
            service.close()
        async with McpClient(ethereum.gateway(world, "alice")) as alice:
            status = await alice.call("status")
            assert len(status["peers"]) == 2 and status["parameters"]["chain_id"] == 31337
            profile = await alice.call("call_tool", operation="profiles.show", arguments={"profile": ethereum.PROFILE})
            assert profile["ok"]
            sent = await alice.call("send_message", text="Let's inspect the profile before approving anything")
        async with McpClient(ethereum.gateway(world, "bob")) as bob:
            messages = await bob.call("wait_for_update", after=0, timeout_s=0)
            assert messages["messages"][0]["sequence"] == sent["sequence"]
            assert messages["messages"][0]["sender"] == "alice"
        assert all(not node["projects"] for node in data.load_run(world)["ethereum"]["participants"])
        proposal = {"project": "vote", "goal": status["goal"], "profile": ethereum.PROFILE,
                    "participants": status["participants"], "parameters": status["parameters"],
                    "accepted_assumptions": list(profile["result"]["assumptions"]), "limits": {"timeout_seconds": 3600}}
        async with McpClient(ethereum.gateway(world, "alice")) as alice:
            created = await alice.call("call_tool", operation="project.create", arguments=proposal)
            assert created["ok"], created
            exported = await alice.call("call_tool", operation="project.export", arguments={"project": "vote"})
            assert exported["ok"], exported
        async with McpClient(ethereum.gateway(world, "bob")) as bob:
            imported = await bob.call("call_tool", operation="project.import", arguments=exported["result"])
            assert imported["ok"], imported
            approved = await bob.call("call_tool", operation="requirements.approve",
                                      arguments={"project": "vote", "spec_digest": imported["result"]["spec_digest"]})
            assert approved["ok"], approved
            assert approved["result"]["approval"]["signer"] == "bob"


@pytest.mark.e2e
@pytest.mark.skipif(os.environ.get("DOVETAIL_E2E") != "1", reason="requires the pinned Anvil runtime")
def test_browser_observes_live_room_codex_sessions_and_actual_contract_receipts(world):
    api = pytest.importorskip("playwright.sync_api")
    from pxc.dovetail import evm, wallet
    from pxc.dovetail.ethereum_rpc import RPC
    from pxc.viewer.server import DIST

    if not (DIST / "index.html").is_file():
        pytest.skip("build exchange/viewer before browser tests")
    base = world / "terminals/alice/codex"
    (base / "sessions").mkdir(parents=True)
    (base / "auth.json").write_text('{"secret":"never expose this"}')
    path = base / "sessions/live.jsonl"
    path.write_text(json.dumps({"type": "response_item", "payload": {
        "type": "message", "role": "assistant", "content": [{"text": "Inspecting the proposal independently"}]}}) + "\n")
    errors = []
    with ethereum.infrastructure(world) as runtime, observer(world, 0) as address, api.sync_playwright() as playwright:
        executable = os.environ.get("PLAYWRIGHT_CHROMIUM_EXECUTABLE")
        browser = playwright.chromium.launch(**({"executable_path": executable} if executable else {}))
        try:
            page = browser.new_page()
            page.on("pageerror", lambda error: errors.append(str(error)))
            page.goto(address["url"])
            api.expect(page.get_by_role("heading", name="Live Ethereum ballot")).to_be_visible()
            api.expect(page.get_by_text("Waiting for this agent to create or import a proposal.")).to_have_count(3)
            page.get_by_label("Codex session").select_option(str(path.relative_to(world)))
            page.get_by_text("assistant ·", exact=False).click()
            api.expect(page.get_by_text("Inspecting the proposal independently", exact=True)).to_be_visible()
            ethereum.send(world, "alice", "all", "<img src=x onerror=alert(1)> Please inspect the proposal", {})
            api.expect(page.get_by_text("<img src=x onerror=alert(1)> Please inspect the proposal", exact=True)).to_be_visible(timeout=10000)
            api.expect(page.locator("img")).to_have_count(0)
            rpc = RPC(runtime["chain"]["rpc_url"], 31337)
            accounts = [wallet.account(world / "nodes" / actor, actor) for actor in ethereum.ACTORS]
            bytecode = "0x" + (PROJECT_ROOT.parent / "ethereum/artifacts/creation.hex").read_text().strip()
            creation = evm.creation_data({"creation_bytecode": bytecode}, "ab" * 32, [account.address for account in accounts], 3)
            transaction = evm.send_local(rpc, accounts[0], creation, gas=5_000_000)
            contract = rpc.receipt(transaction, 1)["receipt"]["contractAddress"]
            for account in accounts:
                payload = evm.calldata("attest(bytes32,uint8)", ["bytes32", "uint8"], [bytes.fromhex("cd" * 32), 1])
                attestation = evm.send_local(rpc, account, payload, contract)
            page.get_by_role("button", name=attestation, exact=True).click(timeout=15000)
            api.expect(page.get_by_text("Receipt: succeeded", exact=True)).to_be_visible()
            api.expect(page.get_by_text("Finalized(bytes32,uint8)", exact=True)).to_be_visible()
            page.get_by_text("Finalized(bytes32,uint8)", exact=True).click()
            api.expect(page.locator("main")).to_contain_text("0x" + "cd" * 32)
            response = page.request.get(address["url"] + "/api/terminal", params={"run": world.name, "path": "terminals/alice/codex/auth.json"})
            assert response.status == 404
            api.expect(page.get_by_text("Waiting for this agent to create or import a proposal.")).to_have_count(3)
        finally:
            browser.close()
    assert errors == []
