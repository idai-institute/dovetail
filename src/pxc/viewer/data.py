"""Read-only view of demo/live worlds: everything the viewer shows, assembled from the world's files.

A run is a directory containing `host.toml` (a world from `pxc host init` / `pxc host demo`); its
`evidence.json` is optional (demos write it, live worlds may not have one). Databases are opened
read-only, so viewing never changes a run.
"""
from __future__ import annotations

import json
import sqlite3
import tomllib
from pathlib import Path
from typing import Any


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
    except sqlite3.OperationalError:  # table absent in an older or partial world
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
        if (directory / "host.toml").is_file():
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
    # Runs recorded before agreements became sessions have no `run` column: each was run 1.
    numbered = any(r["name"] == "run" for r in _rows(conn, "PRAGMA table_info(runs)"))
    run_col = "run" if numbered else "1 AS run"
    runs = _decode(_rows(conn, f"SELECT exchange_url, neg_id, {run_col}, exchange_id, client, provider, round, "
                               "package_sha256, status, outputs_json, output_sha256, error, opened_by, opened_at, "
                               "started_at, finished_at FROM runs ORDER BY neg_id, run"))
    for run_row in runs:  # which slots arrived and from whom; payloads stay private
        run_row["inputs"] = _rows(conn, "SELECT slot, submitted_by, submitted_at FROM run_inputs "
                                        "WHERE exchange_url = ? AND neg_id = ?" + (" AND run = ?" if numbered else ""),
                                  (run_row["exchange_url"], run_row["neg_id"], *([run_row["run"]] if numbered else [])))
    return {"runs": runs, "reports": _decode(_rows(conn, "SELECT * FROM run_reports ORDER BY report_id"))}


def load_run(run: Path) -> dict[str, Any]:
    parties = [_party(run, p) for p in sorted((run / "agents").glob("*.toml"))]
    return {
        "path": str(run),
        "evidence": _evidence(run),
        "host": _toml(run / "host.toml"),
        "exchanges": [_exchange(p) for p in _exchange_dbs(run)],
        "parties": parties,
        "executor": _executor(run),
    }


def read_transcript(run: Path, path: str) -> list[Any]:
    """A turn transcript (JSONL) inside the run directory. Paths are recorded as absolute; a run that
    was moved or copied keeps working because the path is re-anchored at its `state/` part."""
    target = Path(path).resolve()
    if run.resolve() not in target.parents and "state" in Path(path).parts:
        parts = Path(path).parts
        target = (run / Path(*parts[parts.index("state"):])).resolve()
    if run.resolve() not in target.parents or target.suffix not in (".jsonl", ".json") or not target.is_file():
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
             (dovetail_source(), "Dovetail library (pinned submodule)")]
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
