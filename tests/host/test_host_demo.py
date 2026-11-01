"""End-to-end scenarios over real HTTP servers, stdio gateways and scripted backends (fake Lean)."""
from pathlib import Path

import pytest

from pxc.host.demo import SCENARIOS, run_scenario


@pytest.mark.parametrize("name", list(SCENARIOS))
async def test_scenario(name: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, request: pytest.FixtureRequest):
    monkeypatch.setenv("PXC_LOG_LEVEL", "WARNING")
    if name == "counter":  # shared with the viewer tests
        evidence = request.getfixturevalue("counter_run")[1]
    else:
        if name != "untrusted":  # the shortest scenario spawns real stdio gateways; the rest skip ~2 s per spawn
            monkeypatch.setenv("PXC_GATEWAY_IN_PROCESS", "1")
        evidence = await run_scenario(name, tmp_path / name, lean="fake", timeout_s=120, verbose=False)
    assert evidence["state"] == SCENARIOS[name].expect.value
    assert evidence["passed"], (evidence["problems"], evidence["timeline"])
    assert evidence["completed_runs"] == SCENARIOS[name].expect_runs
    kinds = [e["kind"] for e in evidence["events"]]
    if name == "leaky":
        assert "accepted" not in kinds and evidence["negotiation"]["decline"]["by"] == "alice"
    if name == "counter":
        assert kinds.count("proposed") == 2 and "review_decided" in kinds
    if SCENARIOS[name].expect_runs:
        # one negotiation, then the agreement is reused: a run_opened/run_completed pair per run
        assert kinds.count("accepted") == 1
        assert kinds.count("run_opened") == kinds.count("run_completed") == SCENARIOS[name].expect_runs
    if name == "session":
        assert any("all 2 runs of the agreement are used" in (turn["final_text"] or "")
                   for turn in evidence["turns"]["alice"])
    if name == "untrusted":
        assert evidence["negotiation"]["decline"]["code"] == "untrusted_client"
