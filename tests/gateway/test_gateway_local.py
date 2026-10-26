"""Placement rules, the local store, the CLI parser and the stdio entry point."""
import argparse
import os
import sys
from pathlib import Path

import pytest
from mcp.client.stdio import StdioServerParameters

from pxc.core.clock import FakeClock
from pxc.core.config import PROJECT_ROOT
from pxc.core.fakes import FakeLeanToolkit
from pxc.core.mcp_client import McpClient
from pxc.core.models import CheckReceipt, Package, SpecSource
from pxc.gateway import placement
from pxc.gateway.cli import file_diff, register
from pxc.gateway.placement import PlacementError
from pxc.gateway.store import GatewayStore

BOB = "Dovetail/Exchange/Candidates/bob"


@pytest.mark.parametrize("path", [
    f"{BOB}/../alice/X.lean", "Dovetail/Exchange/Candidates/bobby/X.lean", f"{BOB}/X.py", f"/{BOB}/X.lean",
    "Dovetail/Core.lean", BOB + ".lean", f"{BOB}\\X.lean",
])
def test_check_paths_rejects(path: str):
    with pytest.raises(PlacementError):
        placement.check_paths("bob", "Candidates", [path])


def test_place_verified_writes_missing_skips_identical_refuses_different(tmp_path: Path):
    lean = FakeLeanToolkit(tmp_path)
    files = {f"{BOB}/NaR1.lean": "a", f"{BOB}/NaR1Exec.lean": "b"}
    assert placement.place_verified(lean, "bob", "Candidates", files) == sorted(files)
    assert placement.place_verified(lean, "bob", "Candidates", files) == []
    (tmp_path / f"{BOB}/NaR1.lean").write_text("changed")
    with pytest.raises(PlacementError, match="not overwritten"):
        placement.place_verified(lean, "bob", "Candidates", files)
    assert (tmp_path / f"{BOB}/NaR1.lean").read_text() == "changed"
    with pytest.raises(PlacementError, match="changed while"):
        placement.assert_unchanged(lean, "bob", "Candidates", files)


def test_place_verified_refuses_symlinks(tmp_path: Path):
    lean = FakeLeanToolkit(tmp_path)
    target = tmp_path / "Dovetail/Exchange/Requests/alice/Spec.lean"
    target.parent.mkdir(parents=True)
    target.write_text("client's spec")
    link = tmp_path / f"{BOB}/NaR1.lean"
    link.parent.mkdir(parents=True)
    link.symlink_to(target)
    with pytest.raises(PlacementError, match="symlink"):
        placement.place_verified(lean, "bob", "Candidates", {f"{BOB}/NaR1.lean": "evil"})
    assert target.read_text() == "client's spec"


def test_collect_own_matches_one_version(tmp_path: Path):
    lean = FakeLeanToolkit(tmp_path)
    root = tmp_path / BOB
    for name in ("NaR1.lean", "NaR1Exec.lean", "NaR12.lean", "NaR2.lean", "NaR1Parts/A.lean", "Other.lean"):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(name)
    found = placement.collect_own(lean, "bob", "Candidates", "NaR1")
    assert sorted(found) == [f"{BOB}/NaR1.lean", f"{BOB}/NaR1Exec.lean", f"{BOB}/NaR1Parts/A.lean"]


@pytest.mark.parametrize("given, expected", [
    ("X.lean", f"{BOB}/X.lean"), ("mine/X.lean", f"{BOB}/X.lean"), (f"{BOB}/X.lean", f"{BOB}/X.lean"),
    ("./sub/X.lean", f"{BOB}/sub/X.lean"),
])
def test_normalize_own_path(given: str, expected: str):
    assert placement.normalize_own_path("bob", "Candidates", given) == expected


def test_store_round_trips(tmp_path: Path):
    clock = FakeClock()
    store = GatewayStore(tmp_path / "gateway.db", clock)
    store.create_draft("ng_000000000001", "bob", "t", "e")
    assert store.drafts("draft")[0]["provider"] == "bob"
    source = SpecSource(module="M", declaration="M.specification", files={"M.lean": "x"})
    store.put_seal("ng_000000000001", 1, "self", source, "s" * 64, None, "e")
    assert store.seal("ng_000000000001", 1).source == source and store.seal("ng_000000000001", 1, "peer") is None
    store.mark_seal_posted("ng_000000000001", 1)
    assert store.seal("ng_000000000001", 1).posted
    now = clock.now()
    receipt = CheckReceipt(kind="check-request", ok=True, request_satisfied=True, package_sha256="p" * 64,
                           spec_seal_sha256="e" * 64, spec_source_sha256="s" * 64, started_at=now, finished_at=now)
    store.add_receipt("verify", "ng_000000000001", 1, receipt)
    assert store.receipts("verify", "p" * 64, "s" * 64) == [receipt]
    assert store.receipts("self_check", "p" * 64) == [] and store.receipts("verify", "p" * 64, "x") == []
    package = Package(files={"a.lean": "x"}, manifest={})
    store.put_package("ng_000000000001", 1, package, "d" * 64)
    assert store.package("ng_000000000001", 1) == (package, "d" * 64, None)
    store.audit("accept", "ng_000000000001", False, ["no receipt"], round=1)
    assert store.audit_log("ng_000000000001")[0]["reasons"] == ["no receipt"]
    store.set_cursor("ex", 7)
    assert store.cursor("ex") == 7 and store.cursor("other") == 0
    store.close()
    reopened = GatewayStore(tmp_path / "gateway.db", clock)
    assert reopened.receipts("verify", "p" * 64) == [receipt]


def test_file_diff_ignores_round_numbers():
    neg = "ng_0123456789ab"
    old = {f"{BOB}/N0123456789abR1.lean": "namespace Dovetail.Exchange.Candidates.bob.N0123456789abR1\nx\n"}
    new = {f"{BOB}/N0123456789abR2.lean": "namespace Dovetail.Exchange.Candidates.bob.N0123456789abR2\ny\n"}
    diff = file_diff(old, new, neg)
    assert "-x" in diff and "+y" in diff and "namespace" not in diff.replace(" namespace", "")
    assert file_diff(old, old, neg) == "(no changes)\n"


def test_cli_registers_review_and_gateway_commands():
    parser = argparse.ArgumentParser()
    register(parser.add_subparsers(dest="command"))
    args = parser.parse_args(["review", "approve", "rv_1", "--config", "a.toml", "--note", "ok"])
    assert (args.decision, args.id, args.note) == ("approved", "rv_1", "ok")
    assert parser.parse_args(["review", "reject", "ng_0123456789ab", "--config", "a.toml"]).decision == "rejected"
    assert parser.parse_args(["gateway", "serve", "--config", "a.toml", "--fake-lean"]).fake_lean


async def test_stdio_entry_point(tmp_path: Path):
    config = tmp_path / "alice.toml"
    config.write_text(f"""
agent_id = "alice"
role = "client"
state_dir = "{tmp_path / 'state'}"
exchanges = [{{exchange_id = "ex_a", url = "http://127.0.0.1:9/exchange/mcp", token_env = "PXC_TEST_TOKEN"}}]
[policy]
agent_id = "alice"
trusted_executors = ["exec1"]
[backends.negotiator]
kind = "scripted"
""")
    env = {**os.environ, "PXC_DOVETAIL_WORKSPACE": str(tmp_path / "dovetail"),
           "PYTHONPATH": str(PROJECT_ROOT / "src")}
    params = StdioServerParameters(command=sys.executable, args=["-m", "pxc.gateway", "--config", str(config),
                                                                 "--fake-lean"], env=env)
    async with McpClient(params) as client:
        tools = await client.tool_names()
        assert {"accept", "verify_proposal", "status"} <= set(tools)
        policy = await client.call("my_policy")
        assert policy["agent_id"] == "alice" and policy["exchanges"] == ["ex_a"]
        draft = await client.call("draft_spec", provider="bob", title="t", english="e",
                                  lean_text="def specification := 1")
        assert draft["seal_sha256"]
    assert (tmp_path / "state" / "gateway.db").is_file()
    assert (tmp_path / "dovetail" / draft["path"]).is_file()
