"""Scripted demo with real Lean through the party gateways (docs/design/negotiation-loop.md, step 3):
a truthful-only spec is refused at accept by J2; after a counter with the owner's properties, accept
passes. Run with `env -u UV_PROJECT_ENVIRONMENT uv run pytest tests/lean/test_auction_gateway_lean.py -m lean -s`."""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from pxc.core.config import PROJECT_ROOT
from pxc.core.mcp_client import ToolCallError
from pxc.core.models import AcceptanceCondition, OwnerCase
from pxc.lean import LeanToolkit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from gateway_world import World, call  # noqa: E402

pytestmark = pytest.mark.lean

STANDARD = ["auction/truthful", "auction/individually-rational", "auction/efficient"]
FIX = json.loads((PROJECT_ROOT / "eval" / "sats" / "fixtures" / "gsvm-004.json").read_text())
CASE = OwnerCase(case_id="gsvm-004", stdin={"others": FIX["bids"][1:], "bid": FIX["bids"][0]},
                 expected={"bundle": [2], "payment": "27"})


async def test_truthful_only_spec_refused_at_accept(tmp_path):
    world = World(tmp_path)
    world.lean = LeanToolkit(receipts_dir=tmp_path / "receipts")
    bob = world.party("pxctest_provider", "provider", library=True, trusted_libraries=["pxc-library"])
    alice = world.party("pxctest_client", "client", library=True, catalog=True, trusted_libraries=["pxc-library"],
                        require_human_review="never",
                        acceptance=AcceptanceCondition(english="Truthful, IR and efficient for me.",
                                                       properties=STANDARD, cases=[CASE]))
    await call(bob, "publish_card", display_name="Market")
    draft = await call(alice, "draft_spec", provider="pxctest_provider", title="SATS auction",
                       english="My bid must be truthful.", library_entry="auction/sats",
                       params={"properties": ["auction/truthful"]})
    neg_id = draft["neg_id"]
    await call(alice, "pose_problem", neg_id=neg_id)
    await call(bob, "propose_library", neg_id=neg_id)

    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert verified["passed"], verified
    assert verified["acceptance"]["j2_adequate"]["ok"] is False
    assert verified["acceptance"]["j3_cases"]["ok"] is True  # the code is VCG; the spec is what is weak
    with pytest.raises(ToolCallError, match="J2"):
        await call(alice, "accept", neg_id=neg_id)

    await call(alice, "counter", neg_id=neg_id, english="I also need IR and efficiency.",
               library_entry="auction/sats", params={"properties": STANDARD})
    await call(bob, "propose_library", neg_id=neg_id)
    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert verified["acceptance"]["j2_adequate"]["ok"] is True
    assert verified["acceptance"]["j3_cases"]["ok"] is True
    accepted = await call(alice, "accept", neg_id=neg_id)
    assert accepted["state"] == "accepted"
