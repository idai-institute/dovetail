"""Read-only view of demo/live worlds: everything the viewer shows, assembled from the world's files.

A run is a directory containing `host.toml` (a world from `pxc host init` / `pxc host demo`); its
`evidence.json` is optional (demos write it, live worlds may not have one). Databases are opened
read-only, so viewing never changes a run.
"""
from __future__ import annotations

import json
import re
import sqlite3
import tomllib
from pathlib import Path
from typing import Any
from urllib.parse import urlparse

from . import terminals


def is_run(path):
    if (path / "host.toml").is_file():
        return True
    config = path / "showcase.json"
    return config.is_file() and json.loads(config.read_text()).get("mode") == "ethereum"


def _ro(path: Path) -> sqlite3.Connection | None:
    if not path.is_file():
        return None
    conn = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    conn.row_factory = sqlite3.Row
    return conn


def _rows(conn: sqlite3.Connection | None, sql: str, params: tuple = ()) -> list[dict[str, Any]]:
    if conn is None:
        return []
    try:
        return [dict(row) for row in conn.execute(sql, params)]
    except sqlite3.OperationalError:
        return []


def _json(value: Any) -> Any:
    if isinstance(value, str) and value[:1] in "{[":
        try:
            return json.loads(value)
        except json.JSONDecodeError:
            return value
    return value


def _decode(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [{k: _json(v) for k, v in row.items()} for row in rows]


def find_runs(root: Path, depth: int = 3) -> list[Path]:
    root = root.resolve()
    found: list[Path] = []

    def walk(directory: Path, level: int) -> None:
        if is_run(directory):
            found.append(directory)
            return
        if level >= depth:
            return
        for child in sorted(p for p in directory.iterdir() if p.is_dir() and not p.name.startswith(".")):
            if child.name not in ("state", "secrets", "fake-dovetail", "agents"):
                walk(child, level + 1)

    if root.is_dir():
        walk(root, 0)
    return found


def run_summary(root: Path, run: Path) -> dict[str, Any]:
    if not (run / "host.toml").exists():
        config = json.loads((run / "showcase.json").read_text())
        return {"name": str(run.relative_to(root)) if run != root else run.name, "scenario": "ethereum",
                "state": "recorded", "expected_state": None, "passed": None, "title": config["task"],
                "negotiations": 0, "modified": (run / "showcase.json").stat().st_mtime}
    evidence = _evidence(run)
    negotiations = [n for x in _exchange_dbs(run) for n in _rows(_ro(x), "SELECT * FROM negotiations")]
    latest = max(negotiations, key=lambda n: n["updated_at"], default=None)
    return {
        "name": str(run.relative_to(root)) if run != root else run.name,
        "scenario": evidence.get("scenario"),
        "state": evidence.get("state") or (latest or {}).get("state"),
        "expected_state": evidence.get("expected_state"),
        "passed": evidence.get("passed"),
        "title": (latest or {}).get("title"),
        "negotiations": len(negotiations),
        "modified": max((p.stat().st_mtime for p in run.glob("state/*/*.db")), default=run.stat().st_mtime),
    }


def _evidence(run: Path) -> dict[str, Any]:
    path = run / "evidence.json"
    return json.loads(path.read_text()) if path.is_file() else {}


def _exchange_dbs(run: Path) -> list[Path]:
    return sorted((run / "state" / "server").glob("*.db"))


def _toml(path: Path) -> dict[str, Any]:
    with open(path, "rb") as handle:
        return tomllib.load(handle)


def _exchange(path: Path) -> dict[str, Any]:
    conn = _ro(path)
    meta = {r["key"]: r["value"] for r in _rows(conn, "SELECT * FROM meta")} if conn else {}
    negotiations = []
    for neg in _rows(conn, "SELECT * FROM negotiations ORDER BY created_at"):
        nid = neg["neg_id"]
        proposals = _decode(_rows(conn, "SELECT * FROM proposals WHERE neg_id = ? ORDER BY round", (nid,)))
        for proposal in proposals:
            body = _rows(conn, "SELECT body FROM packages WHERE sha256 = ?", (proposal["package_sha256"],))
            proposal["package"] = _json(body[0]["body"]) if body else None
        negotiations.append({
            **_decode([neg])[0],
            "specs": _decode(_rows(conn, "SELECT * FROM specs WHERE neg_id = ? ORDER BY version", (nid,))),
            "proposals": proposals,
            "messages": _decode(_rows(conn, "SELECT * FROM messages WHERE neg_id = ? ORDER BY rowid", (nid,))),
            "reviews": _decode(_rows(conn, "SELECT * FROM reviews WHERE neg_id = ? ORDER BY requested_at", (nid,))),
            "agreement": (_decode(_rows(conn, "SELECT * FROM agreements WHERE neg_id = ?", (nid,))) or [None])[0],
            "events": _decode(_rows(conn, "SELECT * FROM events WHERE neg_id = ? ORDER BY event_id", (nid,))),
            "runs": _decode(_rows(conn, "SELECT * FROM runs WHERE neg_id = ? ORDER BY run", (nid,)))
            if any(r["name"] == "neg_id" for r in _rows(conn, "PRAGMA table_info(runs)")) else [],
        })
    providers = _decode(_rows(conn, "SELECT * FROM providers"))
    return {"exchange_id": meta.get("exchange_id", path.stem), "negotiations": negotiations, "providers": providers}


def _party(run: Path, config_path: Path) -> dict[str, Any]:
    config = _toml(config_path)
    state = Path(config.get("state_dir", run / "state" / config["agent_id"]))
    gateway, runner = _ro(state / "gateway.db"), _ro(state / "runner.db")
    inputs = {}
    for path in sorted((state / "inputs").rglob("*.json")) if (state / "inputs").is_dir() else []:
        inputs[str(path.relative_to(state / "inputs"))] = _json(path.read_text())
    return {
        "agent_id": config["agent_id"], "role": config["role"], "config": config,
        "receipts": _decode(_rows(gateway, "SELECT * FROM receipts ORDER BY id")),
        "seals": _decode(_rows(gateway, "SELECT * FROM seals ORDER BY created_at")),
        "audit": _decode(_rows(gateway, "SELECT * FROM audit ORDER BY id")),
        "turns": _decode(_rows(runner, "SELECT * FROM turns ORDER BY turn_id")),
        "tasks": _decode(_rows(runner, "SELECT * FROM tasks ORDER BY created_at")),
        "inputs": inputs,
    }


def _executor(run: Path) -> dict[str, Any]:
    conn = _ro(run / "state" / "executor" / "executor.db")
    columns = {r["name"] for r in _rows(conn, "PRAGMA table_info(runs)")}
    numbered = "run" in columns
    run_col = "run" if numbered else "1 AS run"
    exe_col = "executable_sha256" if "executable_sha256" in columns else "NULL AS executable_sha256"
    runs = _decode(_rows(conn, f"SELECT exchange_url, neg_id, {run_col}, exchange_id, client, provider, round, "
                               "package_sha256, status, outputs_json, output_sha256, error, opened_by, opened_at, "
                               f"started_at, finished_at, {exe_col} FROM runs ORDER BY neg_id, run"))
    for run_row in runs:
        run_row["inputs"] = _rows(conn, "SELECT slot, submitted_by, submitted_at FROM run_inputs "
                                        "WHERE exchange_url = ? AND neg_id = ?" + (" AND run = ?" if numbered else ""),
                                  (run_row["exchange_url"], run_row["neg_id"], *([run_row["run"]] if numbered else [])))
    return {"runs": runs, "reports": _decode(_rows(conn, "SELECT * FROM run_reports ORDER BY report_id"))}


def load_run(run: Path, *, audience=False) -> dict[str, Any]:
    if not (run / "host.toml").exists():
        from .ethereum import snapshot
        return {"kind": "ethereum", "path": str(run), "ethereum": snapshot(run), "terminal_sessions": terminals.sessions(run),
                "evidence": {}, "host": {}, "exchanges": [], "parties": [], "executor": {"runs": [], "reports": []}}
    parties = [_party(run, p) for p in sorted((run / "agents").glob("*.toml"))]
    if audience:
        for party in parties:
            party["inputs"] = {}
            party["config"] = {key: party["config"].get(key) for key in ("agent_id", "role", "policy")}
    return {
        "terminal_sessions": terminals.sessions(run), "audience": audience,
        "path": str(run),
        "evidence": _evidence(run),
        "host": _toml(run / "host.toml"),
        "exchanges": [_exchange(p) for p in _exchange_dbs(run)],
        "parties": parties,
        "executor": _executor(run),
        "bench": _bench_record(run),
    }


def _bench_record(run: Path) -> dict[str, Any] | None:
    """The pxbench record when this world is a benchmark episode (`result.json`: answer, extracted, hits, and
    for `pxbench repeat` the later monthly calls and probes), so the conversation can label those runs."""
    path = run / "result.json"
    if not path.is_file():
        return None
    record = _json(path.read_text())
    return record if isinstance(record, dict) and "arm" in record else None


def read_transcript(run: Path, path: str) -> list[Any]:
    """A turn transcript (JSONL) inside the run directory. Paths are recorded as absolute; a run that
    was moved or copied keeps working because the path is re-anchored at its `state/` part."""
    target = Path(path).resolve()
    if run.resolve() not in target.parents and "state" in Path(path).parts:
        parts = Path(path).parts
        target = (run / Path(*parts[parts.index("state"):])).resolve()
    if (run.resolve() not in target.parents or "transcripts" not in target.relative_to(run.resolve()).parts
            or target.suffix not in (".jsonl", ".json") or not target.is_file() or target.stat().st_size > 16_777_216):
        raise FileNotFoundError(path)
    text = target.read_text()
    if target.suffix == ".json":
        return [_json(text)]
    return [_json(line) for line in text.splitlines() if line.strip()]


def _module_roots(run: Path) -> list[tuple[Path, str]]:
    """Where a module's source can come from, most specific first, with how it is trusted."""
    from ..core.config import PROJECT_ROOT, dovetail_source, dovetail_workspace
    roots = [(run / "fake-dovetail", "shared tree (this run)"),
             (PROJECT_ROOT / "lean", "pxc library module (shared tree, not in any package digest)"),
             (dovetail_workspace(), "shared checking tree"),
             (dovetail_source(), "Dovetail library (repository root)")]
    return [(root, origin) for root, origin in roots if root.is_dir()]


def resolve_module(run: Path, name: str) -> dict[str, Any]:
    """Source of a Lean module by name, from the first root that has it."""
    if not name.replace(".", "").replace("_", "").isalnum() or ".." in name:
        raise FileNotFoundError(name)
    rel = name.replace(".", "/") + ".lean"
    for root, origin in _module_roots(run):
        path = root / rel
        if path.is_file():
            if "Exchange/Candidates/" in rel or "Exchange/Requests/" in rel:
                origin = "party file in the shared tree"
            elif not name.startswith("Dovetail.Exchange."):
                origin = "Dovetail library (pinned; trusted foundation)"
            return {"name": name, "path": str(path), "origin": origin, "text": path.read_text()}
    raise FileNotFoundError(name)


_SKIP = ("state", "secrets", "fake-dovetail", "agents", "report", "alice", "bob", "lean", "node_modules")


def find_benchmarks(root: Path, depth: int = 3) -> list[Path]:
    root = root.resolve()
    found: list[Path] = []

    def walk(directory: Path, level: int) -> None:
        if (directory / "report" / "episodes.json").is_file():
            found.append(directory)
            return
        if level >= depth or (directory / "host.toml").is_file():
            return
        for child in sorted(p for p in directory.iterdir() if p.is_dir() and not p.name.startswith(".")):
            if child.name not in _SKIP:
                walk(child, level + 1)

    if root.is_dir():
        walk(root, 0)
    return found


def load_benchmark(bench: Path) -> dict[str, Any]:
    return json.loads((bench / "report" / "episodes.json").read_text())


def benchmark_summary(root: Path, bench: Path) -> dict[str, Any]:
    report = load_benchmark(bench)
    return {"name": str(bench.relative_to(root)) if bench != root else bench.name,
            "episodes": len(report.get("episodes", [])), "generated": report.get("generated"),
            "arms": report.get("arms", [])}


def episode_dir(bench: Path, episode: str) -> Path:
    if not episode or "/" in episode or "\\" in episode or episode.startswith("."):
        raise FileNotFoundError(episode)
    target = (bench / episode).resolve()
    if target.parent != bench.resolve() or not target.is_dir():
        raise FileNotFoundError(episode)
    return target


def _jsonl(path: Path) -> list[Any]:
    if not path.is_file():
        return []
    out = []
    for line in path.read_text(errors="replace").splitlines():
        if line.strip():
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                out.append({"unparsed": line})
    return out


_PROPOSAL = re.compile(r"\[program proposal from (\w+), sha256=([0-9a-f]+)\]\s*```(?:python)?\n(.*?)```", re.S)


def _split_reply(text: Any) -> tuple[str, list[dict[str, Any]]]:
    """A provider reply, with any program proposals appended to it pulled out as {sha256, source}."""
    if not isinstance(text, str):
        return ("" if text is None else json.dumps(text)), []
    proposals = [{"from": m.group(1), "sha256": m.group(2), "source": m.group(3)} for m in _PROPOSAL.finditer(text)]
    return _PROPOSAL.sub("", text).strip(), proposals


def _wire(path: Path) -> tuple[dict[str, Any], list[tuple[float, str]]]:
    """Request count, methods (JSON-RPC method or HTTP verb + path), and when each A2A message was sent."""
    requests, methods, sent = 0, {}, []
    for line in _jsonl(path):
        if not isinstance(line, dict) or line.get("dir") != "request":
            continue
        requests += 1
        body = _json(line.get("body") or "")
        method = body.get("method") if isinstance(body, dict) else None
        if not method:
            method = f"{line.get('method', '?')} {urlparse(line.get('url', '')).path}"
        methods[method] = methods.get(method, 0) + 1
        try:
            parts = body["params"]["message"]["parts"]
            sent.append((line.get("t", 0), "".join(p.get("text", "") for p in parts)))
        except (KeyError, TypeError, AttributeError):
            pass
    return {"requests": requests, "methods": methods}, sent


def episode_conversation(ep: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Everything that happened in an A2A episode, ordered by time: alice's messages and bob's replies (with
    proposed programs), bob's tool calls, programs registered with and run by the executor, alice's submissions."""
    wire, sent = _wire(ep / "wire.jsonl")
    executor = _jsonl(ep / "executor.jsonl")
    runs = [e for e in executor if isinstance(e, dict) and e.get("event") == "run"]
    events: list[dict[str, Any]] = []
    last_t = 0.0
    for call in _jsonl(ep / "client_tools.jsonl"):
        if not isinstance(call, dict):
            continue
        t, tool, args = call.get("t", 0), call.get("tool"), call.get("args") or {}
        if tool == "send_to_provider":
            message = args.get("message", "")
            at = next((s_t for s_t, text in sent if text == message and last_t - 1 <= s_t <= t), None)
            events.append({"t": at if at is not None else last_t or t, "kind": "message", "party": "alice", "text": message})
            text, proposals = _split_reply(call.get("result"))
            events.append({"t": t, "kind": "reply", "party": "bob", "text": text, "proposals": proposals})
        elif tool == "run_agreed_program":
            event = {"t": t, "kind": "run", "party": "alice", "sha256": args.get("sha256"), "query": args.get("query"),
                     "result": _json(call.get("result"))}
            match = next((r for r in runs if r.get("sha256") == args.get("sha256") and r.get("query") == args.get("query")
                          and not r.get("_used")), None)
            if match is not None:
                match["_used"] = True
                event["executor_result"], event["stderr"] = match.get("result"), match.get("stderr")
            events.append(event)
        else:
            events.append({"t": t, "kind": "tool", "party": "alice", "tool": tool, "args": args,
                           "result": _json(call.get("result"))})
        last_t = t
    for e in executor:
        if not isinstance(e, dict):
            continue
        if e.get("event") == "register":
            events.append({"t": e.get("t", 0), "kind": "register", "party": "executor", "sha256": e.get("sha256"),
                           "source": e.get("source")})
        elif e.get("event") == "run" and not e.pop("_used", False):
            events.append({"t": e.get("t", 0), "kind": "run", "party": "executor", "sha256": e.get("sha256"),
                           "query": e.get("query"), "executor_result": e.get("result"), "stderr": e.get("stderr")})
    for call in _jsonl(ep / "provider_tools.jsonl"):
        if isinstance(call, dict):
            events.append({**{k: v for k, v in call.items() if k not in ("t", "tool")}, "t": call.get("t", 0),
                           "kind": "tool", "party": "bob", "tool": call.get("tool"),
                           "result": _json(call.get("result"))})
    order = {"message": 0, "tool": 1, "register": 2, "reply": 3, "run": 4}
    events.sort(key=lambda e: (e["t"] or 0, order.get(e["kind"], 5)))
    return events, wire


def episode_transcripts(ep: Path) -> list[dict[str, Any]]:
    out = []
    for party in ("alice", "bob"):
        base = ep / party / "state" / "transcripts"
        for path in sorted(base.rglob("*.jsonl")) if base.is_dir() else []:
            out.append({"party": party, "path": str(path.relative_to(ep)), "size": path.stat().st_size})
    for name in ("client_tools.jsonl", "provider_tools.jsonl", "executor.jsonl", "wire.jsonl"):
        if (ep / name).is_file():
            out.append({"party": "log", "path": name, "size": (ep / name).stat().st_size})
    return out


def load_episode(root: Path, bench: Path, episode: str) -> dict[str, Any]:
    ep = episode_dir(bench, episode)
    record = next((r for r in load_benchmark(bench).get("episodes", []) if r.get("episode") == episode), None)
    if record is None and (ep / "result.json").is_file():
        record = json.loads((ep / "result.json").read_text())
    if record is None:
        raise FileNotFoundError(episode)
    if record.get("is_world") or (ep / "host.toml").is_file():
        return {"record": record, "run": str(ep.relative_to(root.resolve()))}
    conversation, wire = episode_conversation(ep)
    return {"record": record, "conversation": conversation, "transcripts": episode_transcripts(ep), "wire": wire}


def read_episode_file(bench: Path, episode: str, path: str) -> list[Any]:
    """A JSONL log or transcript inside one episode directory (relative path), parsed line by line."""
    ep = episode_dir(bench, episode)
    target = (ep / path).resolve()
    if ep not in target.parents or target.suffix not in (".jsonl", ".json") or not target.is_file():
        raise FileNotFoundError(path)
    if target.suffix == ".json":
        return [_json(target.read_text())]
    return _jsonl(target)
