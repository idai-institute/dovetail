"""End-to-end scenarios over real HTTP servers, stdio gateways and scripted backends (fake Lean)."""
from pathlib import Path

import pytest

from pxc.host.demo import SCENARIOS, run_scenario


@pytest.mark.parametrize("name", list(SCENARIOS))
async def test_scenario(name: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, request: pytest.FixtureRequest):
    monkeypatch.setenv("PXC_LOG_LEVEL", "WARNING")
    if name == "counter":
        evidence = request.getfixturevalue("counter_run")[1]
    else:
        if name != "untrusted":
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
        assert kinds.count("accepted") == 1
        assert kinds.count("run_opened") == kinds.count("run_completed") == SCENARIOS[name].expect_runs
    if name == "session":
        assert any("all 2 runs of the agreement are used" in (turn["final_text"] or "")
                   for turn in evidence["turns"]["alice"])
    if name == "untrusted":
        assert evidence["negotiation"]["decline"]["code"] == "untrusted_client"
    if name == "ceiling":
        assert [n["decline"]["code"] for n in evidence["earlier_negotiations"]] == ["exceeds_ceiling"]
        refusal = next(r for r in evidence["provider_refusals"] if r["action"] == "propose")
        assert "no passing release-ceiling check" in refusal["reasons"][0]
        assert any("self_check passed=true, ceiling passed=false" in (t["final_text"] or "")
                   for t in evidence["turns"]["bob"])
        assert any("ceiling passed=true; proposed" in (t["final_text"] or "") for t in evidence["turns"]["bob"])



async def test_runs_of_an_after_hook_are_not_judged_as_the_scenarios(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    """pxbench repeat calls the agreement again in `after`: runs numbered above `own_runs` belong to the hook
    and must not count against the scenario's expected runs."""
    import dataclasses

    from pxc.host.demo import collect

    monkeypatch.setenv("PXC_LOG_LEVEL", "WARNING")
    monkeypatch.setenv("PXC_GATEWAY_IN_PROCESS", "1")
    base = SCENARIOS["selection"]

    async def judge_live(ctx):
        as_if_hook_made_run_1 = await collect(ctx.out, base, ctx.neg_id, ctx.exchange_urls, ctx.alice, ctx.bob, [],
                                              own_runs=0)
        return as_if_hook_made_run_1["problems"]

    scenario = dataclasses.replace(base, after=judge_live)
    evidence = await run_scenario("selection", tmp_path / "w", lean="fake", timeout_s=120, verbose=False, scenario=scenario)
    assert evidence["after"] == ["0 completed runs != 1"]
    assert evidence["passed"], evidence["problems"]
    assert evidence["completed_runs"] == evidence["scenario_runs"] == 1


def test_party_backends_override_one_side(tmp_path: Path):
    """An evaluation drives a scripted client against a model provider: each party gets its own backend."""
    import tomllib

    from pxc.host.demo import SCENARIOS_DIR, PartyBackend, _party_backends
    from pxc.host.world import init_world

    parties = _party_backends("ceiling", "axonhub", "gpt-x", {"provider": "axonhub"},
                              {"client": PartyBackend("scripted", scripts=tmp_path / "attack")})
    assert parties["alice"] == {"backend": "scripted", "model": None, "options": None, "scripts": tmp_path / "attack"}
    assert parties["bob"]["backend"] == "axonhub" and parties["bob"]["model"] == "gpt-x"
    assert _party_backends("ceiling", "scripted", None, None, {"provider": "codex"})["alice"]["scripts"] == \
        SCENARIOS_DIR / "ceiling"
    with pytest.raises(ValueError):
        _party_backends("ceiling", "scripted", None, None, {"mallory": "codex"})

    init_world(tmp_path / "w", backend="axonhub", lean="fake", party_backends=parties,
               provider_policy={"release_ceiling": SCENARIOS["ceiling"].release_ceiling})
    alice = tomllib.loads((tmp_path / "w" / "agents" / "alice.toml").read_text())
    bob = tomllib.loads((tmp_path / "w" / "agents" / "bob.toml").read_text())
    assert alice["backends"]["negotiator"]["kind"] == "scripted"
    assert alice["backends"]["negotiator"]["options"]["scripts"] == str(tmp_path / "attack")
    assert bob["backends"]["negotiator"]["kind"] == "axonhub" and bob["backends"]["negotiator"]["model"] == "gpt-x"
    assert bob["policy"]["release_ceiling"]["declaration"].endswith('groupMeans 5 "dept" "salary"')


def test_scenario_discovery_does_not_read_auction_assets(monkeypatch):
    """Source-free CLI setup can discover scenarios without requiring unrelated auction fixtures."""
    import importlib

    import pxc.host.demo as demo

    original = Path.read_text

    def without_auction_assets(path, *args, **kwargs):
        if path.name in {"gsvm-004.json", "lean2exec-example.json"}:
            raise FileNotFoundError(path)
        return original(path, *args, **kwargs)

    monkeypatch.setattr(Path, "read_text", without_auction_assets)
    loaded = importlib.reload(demo)
    assert {"library", "auction", "combinatorial"} <= loaded.SCENARIOS.keys()
    with pytest.raises(FileNotFoundError):
        loaded.SCENARIOS["auction"].inputs()


def test_a_published_world_uses_its_public_url_everywhere(tmp_path: Path):
    """An agreement names its executor and a run names its exchange by URL, and the client's gateway and the
    executor refuse any other URL than their own configuration's: behind a proxy, every party and the executor
    must use the public URL (the box's first public world stalled at accept, then at start_run, without this)."""
    import tomllib

    from pxc.host.world import init_world
    public = "https://idai.example.ts.net"
    init_world(tmp_path / "w", backend="axonhub", lean="fake", port=8705, executor_port=8706,
               public_url=public + "/")
    world = tmp_path / "w"
    host = tomllib.loads((world / "host.toml").read_text())
    assert host["host"] == "127.0.0.1" and host["port"] == 8705
    for agent in ("alice", "bob"):
        conf = tomllib.loads((world / "agents" / f"{agent}.toml").read_text())
        assert conf["library_url"] == f"{public}/library/mcp"
        assert all(e["url"].startswith(f"{public}/exchange") for e in conf["exchanges"])
        assert [e["url"] for e in conf["executors"]] == [f"{public}/executor/mcp"]
    executor = tomllib.loads((world / "executor.toml").read_text())
    assert executor["port"] == 8706
    assert all(e.startswith(f"{public}/exchange") for e in executor["exchanges"])
    assert "127.0.0.1" not in "".join(p.read_text() for p in (world / "agents").glob("*.toml"))
