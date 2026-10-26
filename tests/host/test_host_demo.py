"""End-to-end scenarios over real HTTP servers, stdio gateways and scripted backends (fake Lean)."""
from pathlib import Path

import pytest

from pxc.host.demo import SCENARIOS, run_scenario


@pytest.mark.parametrize("name", ["library", "counter", "untrusted", "leaky", "expiry", "selection"])
async def test_scenario(name: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    monkeypatch.setenv("PXC_LOG_LEVEL", "WARNING")
    evidence = await run_scenario(name, tmp_path / name, lean="fake", timeout_s=120, verbose=False)
    assert evidence["state"] == SCENARIOS[name].expect.value
    assert evidence["passed"], evidence["timeline"]
    kinds = [e["kind"] for e in evidence["events"]]
    if name == "leaky":
        assert "accepted" not in kinds and evidence["negotiation"]["decline"]["by"] == "alice"
    if name == "counter":
        assert kinds.count("proposed") == 2 and "review_decided" in kinds and "completed" in kinds
    if name == "untrusted":
        assert evidence["negotiation"]["decline"]["code"] == "untrusted_client"
