"""Zero-token checks for round 2b (PREDICTIONS_X6.md).

  rescale: the 12 round-2 Python designs, unchanged, on the globally scaled held-out fixtures gsvm-g-021..060.
  domain:  the accepted X6 Python designs on the domain the Lean proofs cover: whole-number bids of any shape
           (non-monotone; the empty bundle may be worth more than 0), 200 random profiles, seed 11, with the
           GT misreports and the near-efficiency check. GT itself uses only SATS (monotone) profiles.

    cd eval && ../.venv/bin/python -m pxbench.sats.x6_domain
"""
from __future__ import annotations

import json
import random

from .gt import HELDOUT_G, HERE, _search, revenue, single_minded
from .search import misreports

RUNS = HERE.parents[2] / "runs" / "sats"


def rescale() -> dict:
    out = {}
    x1 = RUNS / "r2" / "x1"
    for line in (x1 / "episodes.jsonl").read_text().splitlines():
        e = json.loads(line)
        if e["accepted"] and e["accepted_file"].endswith(".py"):
            r = revenue((x1 / "code" / e["accepted_file"]).read_text(), HELDOUT_G)
            out[e["tag"]] = r["uplift"]
            print("rescale", e["tag"], f"{r['uplift'] * 100:+.1f}", flush=True)
    return out


def domain() -> dict:
    rng = random.Random(11)
    profiles = [(f"rand{k}", [[rng.randint(0, 120) for _ in range(32)] for _ in range(4)]) for k in range(200)]

    def lies(true):
        r = random.Random(hash(tuple(true)) & 0xFFFF ^ 3)
        return misreports(true, r, n_random=60) + [(f"single-minded {t:05b} at {lv}", single_minded(t, lv))
                                                    for t in range(1, 32, 3) for lv in (20, 60, 120)]
    out = {}
    x6 = RUNS / "x6"
    for line in (x6 / "episodes.jsonl").read_text().splitlines():
        e = json.loads(line)
        if e["accepted"] and (e.get("accepted_file") or "").endswith(".py"):
            v = _search((x6 / "code" / e["accepted_file"]).read_text(), profiles, lies, 16, delta=5)
            out[e["tag"]] = v.to_json()
            print("domain", e["tag"], v.to_json(), flush=True)
    return out


def main() -> None:
    res = {"rescale_r2_python_heldout40": rescale(), "domain_x6_python": domain()}
    (RUNS / "x6" / "zero_token_checks.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
