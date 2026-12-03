"""End to end with real Lean: a client asks the library for the SATS auction, the provider proposes the
reference, the client verifies and accepts, and the executor builds the agreed package into a native
executable, audits its compiled code (the lean2exec checks) and serves the run from that binary.
Run with `env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/lean/test_native_exec_lean.py -m lean -s`."""
from __future__ import annotations

import json
import platform
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from pxc.core.config import PROJECT_ROOT
from pxc.core.digest import digest
from pxc.core.models import AcceptanceCondition, OwnerCase
from pxc.executor import ExchangeRegistry, McpExchangeReader, build_server
from pxc.lean import LeanToolkit
from pxc.lean.native import STANDARD_AXIOMS

from lean_render import instantiate_models

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "executor"))
from executor_helpers import call as executor_call  # noqa: E402
from gateway_fakes import AgentSession  # noqa: E402
from gateway_world import EXEC, World, call  # noqa: E402

pytestmark = pytest.mark.lean

STANDARD = ["auction/truthful", "auction/individually-rational", "auction/efficient"]
FIX = json.loads((PROJECT_ROOT / "eval" / "sats" / "fixtures" / "gsvm-004.json").read_text())
CLIENT_BID, OTHERS = FIX["bids"][0], FIX["bids"][1:]
EXPECTED = {"bundle": [2], "payment": "27"}
EXCHANGE_URL = "http://127.0.0.1:9/ex_a"
LEAN2EXEC = PROJECT_ROOT.parent / "lean2exec" / ".lake" / "build" / "bin" / "dovetail-auctions"


class ExecutorOnExchange(McpExchangeReader):
    """The executor's in-process connection to the test exchange, as the executor's identity."""

    async def _call(self, tool: str, **arguments: Any) -> Any:
        async with AgentSession(self.url, EXEC.executor_id) as client:
            return await client.call(tool, **arguments)


async def agree_on_sats(world: World) -> str:
    bob = world.party("pxctest_provider", "provider", library=True, trusted_libraries=["pxc-library"])
    alice = world.party("pxctest_client", "client", library=True, catalog=True, trusted_libraries=["pxc-library"],
                        require_human_review="never",
                        acceptance=AcceptanceCondition(english="Truthful, IR and efficient for me.",
                                                       properties=STANDARD,
                                                       cases=[OwnerCase(case_id="gsvm-004", expected=EXPECTED,
                                                                        stdin={"others": OTHERS, "bid": CLIENT_BID})]))
    await call(bob, "publish_card", display_name="Market")
    draft = await call(alice, "draft_spec", provider="pxctest_provider", title="SATS auction",
                       english="My bid must be truthful, individually rational and efficient.",
                       library_entry="auction/sats", params={"properties": STANDARD})
    neg_id = draft["neg_id"]
    await call(alice, "pose_problem", neg_id=neg_id)
    await call(bob, "propose_library", neg_id=neg_id)
    assert (await call(alice, "verify_proposal", neg_id=neg_id))["passed"]
    assert (await call(alice, "accept", neg_id=neg_id))["state"] == "accepted"
    return neg_id


async def test_client_gets_its_auction_outcome_from_the_audited_binary(tmp_path):
    world = World(tmp_path)
    world.lean = LeanToolkit(receipts_dir=tmp_path / "receipts")
    neg_id = await agree_on_sats(world)
    registry = ExchangeRegistry({EXCHANGE_URL: ExecutorOnExchange(world.exchange("ex_a"), None)})
    executor = build_server(tmp_path / "executor.db", registry, world.lean, world.clock, EXEC.executor_id)

    prepared = await executor_call(executor, "pxctest_client", "prepare", exchange_url=EXCHANGE_URL, neg_id=neg_id)
    assert prepared["ok"], prepared
    binary = prepared["executable"]
    assert binary["architecture"] == platform.machine() and binary["audit"]["status"] == "verified"
    assert set(binary["audit"]["axioms"]) <= STANDARD_AXIOMS

    await executor_call(executor, "pxctest_client", "open_run", exchange_url=EXCHANGE_URL, neg_id=neg_id)
    await executor_call(executor, "pxctest_client", "submit_input", neg_id=neg_id, slot="bid", payload=CLIENT_BID)
    await executor_call(executor, "pxctest_provider", "submit_input", neg_id=neg_id, slot="others", payload=OTHERS)
    await executor.drain()
    status = await executor_call(executor, "pxctest_client", "run_status", neg_id=neg_id)
    assert status["status"] == "completed" and status["executable_sha256"] == binary["sha256"], status
    assert await executor_call(executor, "pxctest_client", "get_output", neg_id=neg_id) == EXPECTED


@pytest.mark.skipif(not LEAN2EXEC.is_file(), reason="lean2exec is not built (cd lean2exec && lake build)")
def test_lean2exec_combinatorial_vcg_agrees_on_the_same_bids(tmp_path):
    """`dovetail-auctions run combinatorial` (lean2exec) gives the client the same bundle and payment."""
    def bundles(table: list[int]) -> dict:
        return {"bundles": [{"items": [g for g in range(5) if mask >> g & 1], "value": value}
                            for mask, value in enumerate(table) if mask and value]}
    bids = [CLIENT_BID, *OTHERS]
    request = tmp_path / "combinatorial.json"
    request.write_text(json.dumps({"bidders": 4, "items": 5, "bound": max(map(max, bids)),
                                   "bids": [bundles(t) for t in bids]}))
    done = subprocess.run([str(LEAN2EXEC), "run", "combinatorial", "--input", str(request), "--json"],
                          capture_output=True, text=True, timeout=120, check=True)
    result = json.loads(done.stdout)["result"]
    assert {"bundle": result["bundles"][0], "payment": result["payments"][0]} == EXPECTED


def test_implemented_by_in_the_executed_code_fails_the_audit(tmp_path):
    entry = json.loads((PROJECT_ROOT / "library" / "catalog" / "auction-sats.json").read_text())
    inst = instantiate_models(entry, {"properties": ["auction/truthful"]}, "pxctest_client", "ng_00000000e0b1",
                              1, "pxctest_provider", 1)
    package = inst["package"]
    candidate = package.manifest["module"]
    swapped = (f"import {candidate}\nimport Dovetail.Exchange.Auction.Exec\n\n"
               "def fast (c : Dovetail.Exchange.Auction.Code) : IO UInt32 := pure 0\n\n"
               "@[implemented_by fast]\ndef serve (c : Dovetail.Exchange.Auction.Code) : IO UInt32 :=\n"
               "  Dovetail.Exchange.Auction.Exec.serve c\n\n"
               f"def main : IO UInt32 := serve {candidate}.code\n")
    package = package.model_copy(update={"files": {**package.files, package.entrypoint: swapped}})
    kit = LeanToolkit(receipts_dir=tmp_path / "receipts")
    kit.materialize("pxctest_client", "Requests", inst["spec_source"].files)
    build = kit.build_executable(package, digest(package))
    assert not build.ok and "implemented_by replacement" in build.diagnostics, build.diagnostics


LEAN2EXEC_EXAMPLE = json.loads((PROJECT_ROOT / "demo" / "scenarios" / "combinatorial" / "lean2exec-example.json")
                               .read_text())
LEAN2EXEC_OUTCOME = {"assignment": [0, 0, 2], "bundles": [[0, 1], [], [2]], "payments": ["8", "0", "0"],
                     "welfare": "12"}


def test_combinatorial_reference_runs_lean2exec_example_from_the_audited_binary(tmp_path):
    """The `auction/combinatorial` reference, sized by the negotiation, compiles with its certificate, passes the
    audit and gives lean2exec's documented outcome on lean2exec's own example (docs/USER_GUIDE.md)."""
    entry = json.loads((PROJECT_ROOT / "library" / "catalog" / "auction-combinatorial.json").read_text())
    size = {k: LEAN2EXEC_EXAMPLE[k] for k in ("bidders", "items", "bound")}
    inst = instantiate_models(entry, {**size, "properties": ["combinatorial/truthful", "combinatorial/efficient"]},
                              "pxctest_client", "ng_00000000c0b1", 1, "pxctest_provider", 1)
    package = inst["package"]
    kit = LeanToolkit(receipts_dir=tmp_path / "receipts")
    kit.materialize("pxctest_client", "Requests", inst["spec_source"].files)
    build = kit.build_executable(package, digest(package))
    assert build.ok, build.diagnostics
    bids = LEAN2EXEC_EXAMPLE["bids"]
    run = kit.run_executable(build, json.dumps({"bid": bids[0], "bids": bids[1:]}))
    assert run.ok, run.stderr
    assert json.loads(run.stdout) == {"items": [0, 1], "payment": "8", "outcome": LEAN2EXEC_OUTCOME}
    refused = kit.run_executable(build, json.dumps({"bid": {"wants": [3], "value": 1}, "bids": bids[1:]}))
    assert not refused.ok and "out of range" in refused.stderr


@pytest.mark.skipif(not LEAN2EXEC.is_file(), reason="lean2exec is not built (cd lean2exec && lake build)")
def test_lean2exec_gives_the_same_outcome_on_its_example(tmp_path):
    request = tmp_path / "combinatorial.json"
    request.write_text(json.dumps(LEAN2EXEC_EXAMPLE))
    done = subprocess.run([str(LEAN2EXEC), "run", "combinatorial", "--input", str(request), "--json"],
                          capture_output=True, text=True, timeout=120, check=True)
    result = json.loads(done.stdout)["result"]
    assert result["bundles"] == LEAN2EXEC_OUTCOME["bundles"]
    assert [str(p) for p in result["payments"]] == LEAN2EXEC_OUTCOME["payments"]


def test_open_sats_reference_returns_the_public_outcome_from_the_audited_binary(tmp_path):
    """The public SATS format executes its certified code and includes every bidder's outcome."""
    entry = json.loads((PROJECT_ROOT / "library/catalog/auction-sats-open.json").read_text())
    inst = instantiate_models(entry, {"properties": STANDARD}, "pxctest_client", "ng_00000000a0f1",
                              1, "pxctest_provider", 1)
    kit = LeanToolkit(receipts_dir=tmp_path / "receipts")
    kit.materialize("pxctest_client", "Requests", inst["spec_source"].files)
    package = inst["package"]
    build = kit.build_executable(package, digest(package))
    assert build.ok, build.diagnostics
    run = kit.run_executable(build, json.dumps({"others": OTHERS, "bid": CLIENT_BID}))
    assert run.ok, run.stderr
    result = json.loads(run.stdout)
    assert {key: result[key] for key in EXPECTED} == EXPECTED
    outcome = result["outcome"]
    assert len(outcome["bundles"]) == len(outcome["payments"]) == 4
    assert outcome["bundles"][0] == EXPECTED["bundle"]
    assert outcome["payments"][0] == EXPECTED["payment"]
    assert int(outcome["welfare"]) > 0
