"""A client without Lean (`lean = "none"`): it negotiates library entries and accepts only packages the
trusted library vouches for. It can refuse more than a client with Lean, never accept more."""
from pathlib import Path

import pytest
from gateway_world import SURVEY, World, call, candidate_text, spec_text
from pydantic import ValidationError

from pxc.core.config import AgentConfig, ExchangeEndpoint
from pxc.core.mcp_client import ToolCallError
from pxc.core.models import Policy


async def test_library_trust_accept_without_lean(world: World):
    bob = world.party("bob", "provider", library=True, trusted_libraries=["pxc-library"])
    alice = world.party("alice", "client", library=True, catalog=True, trusted_libraries=["pxc-library"],
                        lean="none")
    await call(bob, "publish_card", display_name="Bob")
    draft = await call(alice, "draft_spec", provider="bob", title="Survey", english="Randomized response.",
                       library_entry=SURVEY, params={})
    assert draft["library"]["entry_id"] == SURVEY and draft["seal_sha256"] is None
    assert "warning" not in draft and "lean" in draft["note"]
    assert any(Path(alice.config.state_dir, "lean").rglob("*.lean"))
    neg_id = draft["neg_id"]
    await call(alice, "pose_problem", neg_id=neg_id)
    proposed = await call(bob, "propose_library", neg_id=neg_id)

    verified = await call(alice, "verify_proposal", neg_id=neg_id)
    assert verified["passed"] and verified["receipt"]["kind"] == "library-trust"
    accepted = await call(alice, "accept", neg_id=neg_id)
    assert accepted["state"] == "accepted" and accepted["evidence"] == "library-trust"
    assert accepted["agreement"]["package_sha256"] == proposed["package_sha256"]


async def test_hand_written_spec_is_refused_without_lean(world: World):
    world.party("bob", "provider")
    alice = world.party("alice", "client", library=True, trusted_libraries=["pxc-library"], lean="none")
    with pytest.raises(ToolCallError, match="runs without Lean.*library_entry"):
        await call(alice, "draft_spec", provider="bob", title="P", english="Projection",
                   lean_text=spec_text("PLACEHOLDER"))


async def test_package_the_library_does_not_vouch_for_is_refused(world: World):
    bob = world.party("bob", "provider", library=True, require_human_review="never")
    alice = world.party("alice", "client", library=True, catalog=True, trusted_libraries=["pxc-library"],
                        lean="none")
    await call(bob, "publish_card")
    draft = await call(alice, "draft_spec", provider="bob", title="S", english="RR", library_entry=SURVEY)
    neg_id = draft["neg_id"]
    await call(alice, "pose_problem", neg_id=neg_id)
    request = next(r for r in (await call(bob, "list_requests"))["requests"] if r["neg_id"] == neg_id)
    module = request["candidate_module"]
    await call(bob, "lean_write", path=request["candidate_path"], text=candidate_text(module))
    await call(bob, "build_package", neg_id=neg_id, notes="own code",
               io={"inputs": {"dataset": "provider", "queries": "client"}, "outputs": {"answers": "client"}})
    assert (await call(bob, "self_check", neg_id=neg_id))["passed"]
    await call(bob, "propose", neg_id=neg_id)

    with pytest.raises(ToolCallError, match="runs without Lean.*does not vouch"):
        await call(alice, "verify_proposal", neg_id=neg_id)
    with pytest.raises(ToolCallError, match="no passing receipt"):
        await call(alice, "accept", neg_id=neg_id)


def _config(tmp_path: Path, role: str, **policy) -> AgentConfig:
    return AgentConfig(agent_id="alice", role=role, state_dir=tmp_path, lean="none",
                       policy=Policy(agent_id="alice", **policy), backends={},
                       exchanges=[ExchangeEndpoint(exchange_id="x", url="http://x", token_env="T")])


def test_lean_none_is_for_clients_that_trust_a_library(tmp_path: Path):
    assert _config(tmp_path, "client", trusted_libraries=["pxc-library"]).lean == "none"
    with pytest.raises(ValidationError, match="clients only"):
        _config(tmp_path, "provider", trusted_libraries=["pxc-library"])
    with pytest.raises(ValidationError, match="trusted_libraries"):
        _config(tmp_path, "client")


def test_gateway_process_starts_without_lean(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    from pxc.core.nolean import NoLeanToolkit
    from pxc.gateway.__main__ import build
    monkeypatch.setenv("PXC_DOVETAIL_WORKSPACE", str(tmp_path / "absent"))
    path = tmp_path / "alice.toml"
    path.write_text('agent_id = "alice"\nrole = "client"\nstate_dir = "state"\nlean = "none"\n'
                    '[[exchanges]]\nexchange_id = "x"\nurl = "http://x"\ntoken_env = "T"\n'
                    '[policy]\nagent_id = "alice"\ntrusted_libraries = ["pxc-library"]\n'
                    '[backends.negotiator]\nkind = "claude"\n')
    gw = build(str(path))
    assert isinstance(gw.lean, NoLeanToolkit) and gw.lean.workspace == tmp_path / "state" / "lean"
