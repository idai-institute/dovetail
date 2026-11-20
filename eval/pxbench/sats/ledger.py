"""One token ledger for every SATS experiment: the cap (15 Mtok, raised to 400 Mtok for round 3) is a total, not per experiment.

Tokens are counted from every `trials*.jsonl` / `calls*.jsonl` under runs/sats/ (each line has `tokens`)
plus runs/sats/ledger_extra.jsonl (ad-hoc calls, e.g. checks of the gateway). A harness calls `charge`
before each model call and stops if the call could cross the cap."""
from __future__ import annotations

import json
from pathlib import Path

from pxc.core.config import PROJECT_ROOT

RUNS = PROJECT_ROOT / "runs" / "sats"
CAP = 400_000_000  # owner raised the cap from 15M (2026-11-20, R3-1)
EXTRA = RUNS / "ledger_extra.jsonl"


def total() -> int:
    n = 0
    for path in list(RUNS.rglob("trials*.jsonl")) + list(RUNS.rglob("calls*.jsonl")) + [EXTRA]:
        if not path.is_file() or "pilot" in path.parts[-2]:  # the e2-pilot copy duplicates e2's first rep
            continue
        for line in path.read_text().splitlines():
            if line.strip():
                n += int(json.loads(line).get("tokens", 0))
    return n


def can_spend(estimate: int, cap: int = CAP) -> bool:
    return total() + estimate <= cap


def note(label: str, tokens: int) -> None:
    EXTRA.parent.mkdir(parents=True, exist_ok=True)
    with EXTRA.open("a") as f:
        f.write(json.dumps({"label": label, "tokens": tokens}) + "\n")
