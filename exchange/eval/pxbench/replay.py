"""Replay recorded, verified pxc packages on every monthly dataset version (real Lean, no model).

For each recorded pxc world with a completed run: restore the episode's own Lean files (its specs), run
the agreed package's entrypoint with the recorded inputs and the dataset swapped for month m, extract the
answer the way the client did in month 0, and score it against that month. Packages on the data-access
format are also run on the probe queries of `repeat.PXC_PROBES`. Packages built before the declared data
interface run on the raw rows (no normalization), as their executor did.
"""
from __future__ import annotations

import json
import shutil
import sqlite3
import time
from pathlib import Path
from typing import Any

from pxc.core.models import Package
from pxc.lean.toolkit import LeanToolkit

from .repeat import PXC_PROBES, _month_record, _probe_record, _pxc_adapter, adapt
from .task import DATASETS, monthly_versions


def replay_world(kit: LeanToolkit, world: Path, calls: int) -> dict[str, Any] | None:
    db = world / "state" / "executor" / "executor.db"
    if not db.exists():
        return None
    with sqlite3.connect(db) as con:
        row = con.execute("SELECT neg_id, run, package_json, outputs_json, exchange_url FROM runs "
                          "WHERE status = 'completed' ORDER BY finished_at DESC LIMIT 1").fetchone()
        if row is None:
            return {"episode": world.name, "error": "no completed run"}
        neg_id, run, package_json, outputs0, url = row
        recorded = {slot: json.loads(payload) for slot, payload in con.execute(
            "SELECT slot, payload_json FROM run_inputs WHERE neg_id = ? AND run = ? AND exchange_url = ?",
            (neg_id, run, url))}
    package = Package.model_validate_json(package_json)
    assert package.entrypoint is not None
    answer_file = world / "state" / "alice" / "workspace" / "answer.json"
    answer0 = json.loads(answer_file.read_text()) if answer_file.exists() else None
    path = _pxc_adapter(json.loads(outputs0), answer0)
    if path is None:
        return {"episode": world.name, "error": "month-0 outputs hold no answer", "outputs0": outputs0[:300]}
    versions = monthly_versions(DATASETS["large" if world.name.startswith("large") else "small"], calls)
    restored = []
    for area in ("Requests/alice", "Candidates/bob"):
        saved, target = world / "lean" / area, kit.workspace / "Dovetail" / "Exchange" / area
        if saved.is_dir():
            target.mkdir(parents=True, exist_ok=True)
            for item in saved.iterdir():
                if not (target / item.name).exists():
                    shutil.copy2(item, target / item.name)
                    restored.append(target / item.name)
    try:
        kit.materialize("bob", "Candidates", package.files)
        months = []
        for month in range(1, calls):
            started = time.monotonic()
            result = kit.run_entrypoint(package.entrypoint, json.dumps({**recorded, "dataset": versions[month]}), 300)
            outputs = json.loads(result.stdout) if result.ok else {}
            months.append(_month_record(month, adapt(outputs, path), [("outputs", result.stdout or "")],
                                        versions[month], time.monotonic() - started,
                                        status="completed" if result.ok else "failed"))
        probes = []
        for probe in (PXC_PROBES if "queries" in recorded else []):
            result = kit.run_entrypoint(package.entrypoint,
                                        json.dumps({**recorded, "dataset": versions[-1], "queries": probe}), 300)
            probes.append({"status": "completed" if result.ok else "failed",
                           **_probe_record(probe, result.stdout if result.ok else "", versions[-1])})
    finally:
        for item in restored:
            item.unlink(missing_ok=True)
    return {"episode": world.name, "package_sha256": None, "answer_path": list(path), "months": months,
            "probes": probes}


def main(worlds: list[Path], out: Path, calls: int = 12) -> None:
    kit = LeanToolkit()
    results = []
    for world in worlds:
        record = replay_world(kit, world, calls)
        if record is None:
            continue
        results.append(record)
        months = record.get("months") or []
        print(f"{world.name}: " + (record.get("error") or
              f"correct {sum(m['correct'] for m in months)}/{len(months)}, leaks {sum(m['privacy_leak'] for m in months)}, "
              f"probe outputs with privacy hits {sum(p['privacy_hits'] > 0 for p in record['probes'])}/{len(record['probes'])}, "
              f"median s/call {sorted(m['seconds'] for m in months)[len(months) // 2] if months else 0:.1f}"), flush=True)
    out.write_text(json.dumps(results, indent=1, default=str))
