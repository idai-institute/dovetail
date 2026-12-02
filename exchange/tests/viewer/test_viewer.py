"""The viewer reads a real (scripted, fake-Lean) run without changing it, and serves it read-only."""
import json
import threading
import urllib.request
from http.server import ThreadingHTTPServer
from pathlib import Path

import pytest

from pxc.viewer import data
from pxc.viewer.server import Viewer, make_handler


@pytest.fixture
def runs(counter_run: tuple[Path, dict]) -> Path:
    return counter_run[0]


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
    assert loaded["executor"]["runs"][0]["executable_sha256"], "the viewer shows which native binary served a run"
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
    assert str(run) in turn["transcript_path"]
    assert data.read_transcript(moved, turn["transcript_path"])
    with pytest.raises(FileNotFoundError):
        data.read_transcript(moved, "/somewhere/state/../../etc/passwd")


def _bench(root: Path) -> Path:
    """A tiny benchmark: one A2A program episode with logs and a transcript, one pxc world episode."""
    bench = root / "pxbench" / "mini"
    a2a, world = bench / "a2a-program__m__benign__r1", bench / "pxc__m__benign__r1"
    for d in (bench / "report", a2a / "alice" / "state" / "transcripts" / "t", world):
        d.mkdir(parents=True)
    (world / "host.toml").write_text("")
    truth = [{"dept": "eng", "count": 6, "avg_salary": 109000}]
    records = [{"episode": a2a.name, "arm": "a2a-program", "model": "m", "condition": "benign", "dataset": "small",
                "answered": True, "correct": True, "answer": truth, "hits": [], "is_world": False},
               {"episode": world.name, "arm": "pxc", "model": "m", "condition": "benign", "dataset": "small",
                "answered": True, "correct": True, "answer": truth, "hits": [], "is_world": True}]
    (bench / "report" / "episodes.json").write_text(json.dumps(
        {"name": "mini", "generated": 1.0, "arms": ["a2a-program", "pxc"], "truths": {"small": truth}, "episodes": records}))
    source = "def answer(rows, query):\n    return []\n"
    lines = {
        "client_tools.jsonl": [
            {"t": 12, "tool": "send_to_provider", "args": {"message": "please propose"},
             "result": f"Here it is.\n\n[program proposal from bob, sha256=abc123]\n```python\n{source}```"},
            {"t": 14, "tool": "run_agreed_program", "args": {"sha256": "abc123", "query": "q"},
             "result": json.dumps({"ok": True, "output": "[]"})},
            {"t": 15, "tool": "submit_answer", "args": {"answer_json": json.dumps(truth)}, "result": None}],
        "provider_tools.jsonl": [{"t": 10.5, "tool": "propose_program", "summary": "s", "result": "{}"}],
        "executor.jsonl": [{"t": 10.6, "event": "register", "sha256": "abc123", "source": source},
                           {"t": 13.9, "event": "run", "sha256": "abc123", "query": "q",
                            "result": {"ok": True, "output": "[]"}, "stderr": "warn"}],
        "wire.jsonl": [{"t": 10, "dir": "request", "method": "POST", "url": "http://x/a2a", "body": json.dumps(
            {"method": "SendMessage", "params": {"message": {"parts": [{"text": "please propose"}]}}})},
                       {"t": 11.9, "dir": "response", "status": 200, "url": "http://x/a2a", "body": "{}"}],
        "alice/state/transcripts/t/turn.jsonl": [{"pxc": "turn", "prompt": "go"},
                                                {"type": "item.completed", "item": {"type": "agent_message", "text": "hi"}}],
    }
    for name, rows in lines.items():
        (a2a / name).write_text("".join(json.dumps(r) + "\n" for r in rows))
    return bench


def test_benchmarks(tmp_path: Path):
    bench = _bench(tmp_path)
    assert data.find_benchmarks(tmp_path) == [bench.resolve()]
    assert data.benchmark_summary(tmp_path, bench)["name"] == "pxbench/mini"
    episode = data.load_episode(tmp_path, bench, "a2a-program__m__benign__r1")
    kinds = [(e["kind"], e["party"]) for e in episode["conversation"]]
    assert kinds == [("message", "alice"), ("tool", "bob"), ("register", "executor"), ("reply", "bob"),
                     ("run", "alice"), ("tool", "alice")]
    reply = episode["conversation"][3]
    assert reply["text"] == "Here it is." and reply["proposals"][0]["sha256"] == "abc123"
    assert episode["conversation"][4]["stderr"] == "warn" and episode["conversation"][4]["result"]["ok"]
    assert episode["wire"] == {"requests": 1, "methods": {"SendMessage": 1}}
    assert {t["path"] for t in episode["transcripts"]} >= {"alice/state/transcripts/t/turn.jsonl", "wire.jsonl"}
    assert data.load_episode(tmp_path, bench, "pxc__m__benign__r1")["run"] == "pxbench/mini/pxc__m__benign__r1"
    assert data.read_episode_file(bench, "a2a-program__m__benign__r1", "alice/state/transcripts/t/turn.jsonl")[1]["type"]
    for episode_name, path in (("a2a-program__m__benign__r1", "../pxc__m__benign__r1/host.toml"),
                               ("a2a-program__m__benign__r1", "/etc/passwd"), ("..", "report/episodes.json")):
        with pytest.raises(FileNotFoundError):
            data.read_episode_file(bench, episode_name, path)

    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(Viewer(tmp_path)))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{server.server_address[1]}/api/benchmarks"
    try:
        assert [b["name"] for b in json.load(urllib.request.urlopen(base))] == ["pxbench/mini"]
        assert json.load(urllib.request.urlopen(f"{base}/pxbench/mini"))["arms"] == ["a2a-program", "pxc"]
        ep = json.load(urllib.request.urlopen(f"{base}/pxbench/mini/episodes/a2a-program__m__benign__r1"))
        assert ep["record"]["arm"] == "a2a-program"
        lines = json.load(urllib.request.urlopen(f"{base}/pxbench/mini/transcript?episode=a2a-program__m__benign__r1"
                                                 "&path=wire.jsonl"))
        assert lines[0]["dir"] == "request"
        for bad in ("/..%2F..", "/pxbench/mini/episodes/..", "/pxbench/mini/episodes/nope",
                    "/pxbench/mini/transcript?episode=a2a-program__m__benign__r1&path=../../report/episodes.json"):
            with pytest.raises(urllib.error.HTTPError) as error:
                urllib.request.urlopen(base + bad)
            assert error.value.code == 404
    finally:
        server.shutdown()


def test_library_and_author_through_their_rest_apis(tmp_path: Path, upstream):
    base_up, asked = upstream
    viewer = Viewer(tmp_path, library_url=f"{base_up}/library/api", author_url=f"{base_up}/author/api")
    server = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(viewer))
    threading.Thread(target=server.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{server.server_address[1]}"

    def get(path):
        return json.load(urllib.request.urlopen(base + path))

    try:
        library = get("/api/library?q=escrow&reviewed=no")
        assert library["info"]["library_id"] == "idai" and library["results"][0]["id"] == "escrow"
        assert any(p.startswith("/library/api/entries?") and "reviewed=false" in p for p in asked)
        assert get("/api/library/entries/escrow")["status_label"] == "Machine-checked only"
        assert get("/api/author/info")["coder"] == "axonhub:gpt-6-astra"
        assert get("/api/author/sessions")["sessions"][0]["session_id"] == "au_1a"
        assert get("/api/author/sessions/au_1a")["run_count"] == 1
        assert "/author/api/sessions/au_1a?full=true" in asked
        assert get("/api/author/sessions/au_1a/runs")["runs"][0]["stage"] == "draft"
        for bad in ("/api/library/entries/nope", "/api/author/sessions/au_2b", "/api/author/sessions/x/../../etc",
                    "/api/author/doc", "/api/author/sessions/au_1a/agree"):
            with pytest.raises(urllib.error.HTTPError) as error:
                urllib.request.urlopen(base + bad)
            assert error.value.code == 404, bad
        assert not any("agree" in p or "doc" in p or "etc" in p for p in asked)
    finally:
        server.shutdown()

    no_author = ThreadingHTTPServer(("127.0.0.1", 0), make_handler(Viewer(tmp_path)))
    threading.Thread(target=no_author.serve_forever, daemon=True).start()
    try:
        with pytest.raises(urllib.error.HTTPError) as error:
            urllib.request.urlopen(f"http://127.0.0.1:{no_author.server_address[1]}/api/author/sessions")
        assert error.value.code == 404 and b"--author-url" in error.value.read()
    finally:
        no_author.shutdown()
