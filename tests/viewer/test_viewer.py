"""The viewer reads a real (scripted, fake-Lean) run without changing it, and serves it read-only."""
import json
import threading
import urllib.request
from http.server import ThreadingHTTPServer
from pathlib import Path

import pytest

from pxc.host.demo import run_scenario
from pxc.viewer import data
from pxc.viewer.server import Viewer, make_handler


@pytest.fixture(scope="module")
def runs(tmp_path_factory: pytest.TempPathFactory) -> Path:
    import asyncio
    root = tmp_path_factory.mktemp("runs")
    asyncio.run(run_scenario("counter", root / "demo" / "counter", lean="fake", timeout_s=120, verbose=False))
    return root


def test_load_run(runs: Path):
    [run] = data.find_runs(runs)
    summary = data.run_summary(runs, run)
    assert summary["name"] == "demo/counter" and summary["passed"] and summary["state"] == "closed"
    loaded = data.load_run(run)
    [neg] = loaded["exchanges"][0]["negotiations"]
    assert [s["version"] for s in neg["specs"]] == [1, 2] and len(neg["proposals"]) == 2
    assert all(p["package"]["files"] for p in neg["proposals"])
    assert any(e["kind"] == "review_decided" for e in neg["events"])
    alice = next(p for p in loaded["parties"] if p["agent_id"] == "alice")
    assert alice["receipts"] and alice["turns"] and "queries.json" in alice["inputs"]
    assert loaded["executor"]["runs"][0]["inputs"] and "payload_json" not in loaded["executor"]["runs"][0]["inputs"][0]
    turn = next(t for t in alice["turns"] if t["trigger"] == "proposed")
    steps = data.read_transcript(run, turn["transcript_path"])
    assert any(isinstance(s, dict) and s.get("tool") == "verify_proposal" for s in steps)
    with pytest.raises(FileNotFoundError):
        data.read_transcript(run, "/etc/passwd")


def test_http(runs: Path):
    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(Viewer(runs)))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{server.server_address[1]}"
    try:
        listing = json.load(urllib.request.urlopen(f"{base}/api/runs"))
        assert [r["name"] for r in listing] == ["demo/counter"]
        detail = json.load(urllib.request.urlopen(f"{base}/api/runs/demo/counter"))
        assert detail["evidence"]["scenario"] == "counter"
        for bad in ("/api/runs/..%2F..", "/api/transcript?run=demo/counter&path=/etc/passwd"):
            with pytest.raises(urllib.error.HTTPError) as error:
                urllib.request.urlopen(base + bad)
            assert error.value.code == 404
    finally:
        server.shutdown()


def test_resolve_module(runs: Path):
    [run] = data.find_runs(runs)
    src = data.resolve_module(run, "Dovetail.Exchange.Reference.Projection")
    assert "def answer" in src["text"] and "not in any package digest" in src["origin"]
    for bad in ("../etc/passwd", "Dovetail.Nope.Missing"):
        with pytest.raises(FileNotFoundError):
            data.resolve_module(run, bad)


def test_moved_run_still_reads_transcripts(runs: Path, tmp_path: Path):
    import shutil
    [run] = data.find_runs(runs)
    moved = tmp_path / "elsewhere" / "counter"
    shutil.copytree(run, moved)
    alice = next(p for p in data.load_run(moved)["parties"] if p["agent_id"] == "alice")
    turn = next(t for t in alice["turns"] if t["trigger"] == "proposed")
    assert str(run) in turn["transcript_path"]  # still the original, absolute path
    assert data.read_transcript(moved, turn["transcript_path"])
    with pytest.raises(FileNotFoundError):
        data.read_transcript(moved, "/somewhere/state/../../etc/passwd")
