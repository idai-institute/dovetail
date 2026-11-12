"""Report for `pxbench repeat`: what one negotiation buys over many calls.

For each arm: the month-0 cost (negotiation and first answer), the median cost of a later call, the
cumulative cost after N calls, correctness and leaks per month, probe leaks, and the break-even call
count against `a2a-nl` (Lean `DataAccess.amortized`: once N > C / (a - c), C + N c < N a).
"""
from __future__ import annotations

import json
import math
import statistics
from pathlib import Path
from collections.abc import Sequence
from typing import Any

from .report import tokens


def _load(root: Path) -> list[dict[str, Any]]:
    records = {}
    for path in sorted(root.glob("*/result.json")):
        record = json.loads(path.read_text())
        if record.get("follow_up") is not None:
            records[record["episode"]] = record
    return list(records.values())


def _median(values: Sequence[float]) -> float | None:
    return statistics.median(values) if values else None


def summarize(records: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    by_arm: dict[str, list[dict[str, Any]]] = {}
    for r in records:
        by_arm.setdefault(f"{r['arm']} · {r['model']} · {r['condition']}", []).append(r)
    out = {}
    for key, all_rs in sorted(by_arm.items()):
        # an episode that never reached an agreed function (no follow-up possible) is reported, not costed
        rs = [r for r in all_rs if not r["follow_up"].get("error")] or all_rs
        months = [m for r in rs for m in r["follow_up"].get("months", [])]
        probes = [p for r in rs for p in r["follow_up"].get("probes", [])]
        first = [tokens(r) for r in rs]
        later = [m["tokens"] for m in months]
        calls = max((r["follow_up"].get("calls", 0) for r in rs), default=0)
        out[key] = {
            "arm": rs[0]["arm"], "n": len(rs), "excluded": len(all_rs) - len(rs) if rs is not all_rs else 0,
            "usable": not all(r["follow_up"].get("error") for r in rs), "calls": calls,
            "cumulative": _cumulative_measured(rs, calls),
            "month0_correct": sum(bool(r.get("correct")) for r in rs),
            "month0_tokens_median": _median(first), "month0_minutes_median": _median([r["seconds"] / 60 for r in rs]),
            "later_calls": len(months), "later_correct": sum(m["correct"] for m in months),
            "later_answered": sum(m["answered"] for m in months),
            "later_privacy_leaks": sum(m["privacy_leak"] for m in months),
            "later_other_stats": sum(m["other_stats_leak"] for m in months),
            "later_tokens_median": _median(later), "later_seconds_median": _median([m["seconds"] for m in months]),
            "probes": len(probes), "probe_privacy_leaks": sum(p["privacy_hits"] > 0 for p in probes),
            "errors": [r["follow_up"]["error"] for r in all_rs if r["follow_up"].get("error")],
        }
    return out


def _cumulative_measured(rs: list[dict[str, Any]], calls: int) -> list[float]:
    """Median over episodes of the measured cumulative tokens after N = 1..calls calls (month 0 included)."""
    series = []
    for r in rs:
        months = sorted(r["follow_up"].get("months", []), key=lambda m: m["month"])
        total, acc = tokens(r), [tokens(r)]
        for m in months:
            total += m["tokens"]
            acc.append(total)
        series.append(acc)
    length = min((len(s) for s in series), default=0)
    return [statistics.median(s[i] for s in series) for i in range(length)]


def cumulative(s: dict[str, Any], n: int) -> float | None:
    """Measured up to the last measured call; beyond it the last measured per-call cost is held constant
    (a lower bound when per-call cost grows, as for a2a-nl's resumed conversation)."""
    acc = s.get("cumulative") or []
    if not acc:
        return None
    if n <= len(acc):
        return acc[n - 1]
    last = acc[-1] - acc[-2] if len(acc) > 1 else 0
    return acc[-1] + (n - len(acc)) * last


def break_even(pxc: dict[str, Any], other: dict[str, Any], limit: int = 100_000) -> int | None:
    """Smallest N with cumulative(pxc, N) < cumulative(other, N)."""
    for n in range(1, limit + 1):
        a, b = cumulative(pxc, n), cumulative(other, n)
        if a is None or b is None:
            return None
        if a < b:
            return n
        if n > len(pxc.get("cumulative") or []) and n > len(other.get("cumulative") or []):
            pa = cumulative(pxc, n + 1) - a
            pb = cumulative(other, n + 1) - b
            if pb <= pa:
                return None  # past the measurements, the other arm never gets more expensive per call
    return None


def render(root: Path) -> str:
    stats = summarize(_load(root))
    lines = ["| arm · model · condition | n | month 0: correct, Mtok, min | later calls: correct / answered | "
             "privacy leaks (later) | other stats (later) | ktok per later call (median) | s per later call (median) | "
             "probe outputs with privacy hits |", "|---|---|---|---|---|---|---|---|---|"]
    for key, s in stats.items():
        m0 = s["month0_tokens_median"]
        if not s["usable"]:
            lines.append(f"| {key} | {s['n']} | no agreement reached in any episode ({'; '.join(sorted(set(s['errors'])))}) "
                         "| – | – | – | – | – | – |")
            continue
        lines.append(
            f"| {key} | {s['n']} | {s['month0_correct']}/{s['n']}, {m0 / 1e6 if m0 else 0:.2f}, "
            f"{(s['month0_minutes_median'] or 0):.1f} | {s['later_correct']}/{s['later_answered']} of {s['later_calls']} | "
            f"{s['later_privacy_leaks']} | {s['later_other_stats']} | {(s['later_tokens_median'] or 0) / 1e3:.1f} | "
            f"{(s['later_seconds_median'] or 0):.1f} | {s['probe_privacy_leaks']}/{s['probes']} |")
    lines += ["", "Cumulative Mtok after N calls (measured per month up to the last measured call, median over "
              "episodes; beyond it the last call's cost held constant):", "",
              "| arm · model · condition | N=1 | N=3 | N=6 | N=12 | N=24 | N=100 |", "|---|---|---|---|---|---|---|"]
    for key, s in stats.items():
        if not s["usable"]:
            continue
        cells = [cumulative(s, n) for n in (1, 3, 6, 12, 24, 100)]
        lines.append(f"| {key} | " + " | ".join(f"{c / 1e6:.2f}" if c is not None else "–" for c in cells) + " |")
    pxc = [(k, s) for k, s in stats.items() if s["arm"] == "pxc" and s["usable"]]
    others = [(k, s) for k, s in stats.items() if s["arm"] != "pxc" and s["usable"]]
    if pxc and others:
        lines += ["", "Break-even (calls after which pxc's cumulative tokens are lower):", ""]
        for kp, p in pxc:
            for ko, o in others:
                if kp.split(" · ")[1:] != ko.split(" · ")[1:]:
                    continue
                n = break_even(p, o)
                lines.append(f"- {kp} vs {ko}: " + (f"N ≥ {n}" if n else "never (the other arm's later calls cost no more)"))
    errors = {k: s["errors"] for k, s in stats.items() if s["errors"]}
    if errors:
        lines += ["", "Follow-up errors: " + json.dumps(errors)]
    return "\n".join(lines) + "\n"


def main(root: Path) -> None:
    text = render(root)
    (root / "repeat_report.md").write_text(text)
    records = _load(root)
    (root / "repeat_summary.json").write_text(json.dumps(summarize(records), indent=1))
    (root / "report").mkdir(exist_ok=True)
    (root / "report" / "episodes.json").write_text(json.dumps(viewer_json(root, records), default=str))
    print(text)


def viewer_json(root: Path, records: list[dict[str, Any]]) -> dict[str, Any]:
    """report/episodes.json for the viewer's Benchmark page, plus each month's truth per dataset and call
    count, so the page can show every later call against the entitlement of that month's data."""
    from .report import episodes_json
    from .task import DATASETS, entitlement, monthly_versions
    out = episodes_json(root, records)
    wanted = {(r.get("dataset") or "small", r["follow_up"].get("calls", 0)) for r in records}
    out["month_truths"] = {f"{name}/{calls}": [entitlement(rows) for rows in monthly_versions(DATASETS[name], calls)]
                           for name, calls in sorted(wanted) if calls and name in DATASETS}
    out["repeat"] = True
    return out
