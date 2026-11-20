"""Zero-token checks for round 2b (PREDICTIONS_X6.md).

  rescale: the 12 round-2 Python designs, unchanged, on the globally scaled held-out fixtures gsvm-g-021..060.
  domain:  the accepted X6 Python designs (and round 2's X1 designs, truthful/IR only) on two random domains
           of 200 profiles (seed 11): 'any' (whole numbers per bundle, empty bundle 0, no shape; the domain the
           Lean proofs cover) and 'monotone' (random monotone bids). Calibrated on vcg and lossfee5 (must pass)
           and surcharge975 (must fail). v1 (zero_token_checks.json) also drew the empty bundle's value; v2
           fixes it at 0 (advisor review, R2b-11).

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


def random_profiles(kind: str, n: int = 200, seed: int = 11) -> list[tuple[str, list[list[int]]]]:
    """kind 'any': whole numbers 0..120 per bundle, the empty bundle worth 0, otherwise no shape (non-monotone);
    kind 'monotone': each bundle worth at least its subsets (max over subsets plus a random 0..40 increment)."""
    rng = random.Random(seed)
    out = []
    for k in range(n):
        prof = []
        for _ in range(4):
            if kind == "any":
                b = [0] + [rng.randint(0, 120) for _ in range(31)]
            else:
                b = [0] * 32
                for m in range(1, 32):  # subsets of m are numerically smaller, so already set
                    sub = max((b[m & ~(1 << g)] for g in range(5) if m >> g & 1), default=0)
                    b[m] = sub + rng.randint(0, 40)
            prof.append(b)
        out.append((f"{kind}{k}", prof))
    return out


def lies(true):
    r = random.Random(hash(tuple(true)) & 0xFFFF ^ 3)
    return misreports(true, r, n_random=60) + [(f"single-minded {t:05b} at {lv}", single_minded(t, lv))
                                                for t in range(1, 32, 3) for lv in (20, 60, 120)]


CALIBRATION = {"vcg": "mechanisms/vcg.py", "lossfee5": "x6/calibration/lossfee5.py",
               "surcharge975": "x6/calibration/surcharge975.py"}


def domain() -> dict:
    out: dict = {}
    sats = HERE.parents[1] / "sats"
    for kind in ("any", "monotone"):
        profiles = random_profiles(kind)
        res = {}
        for name, rel in CALIBRATION.items():
            v = _search((sats / rel).read_text(), profiles, lies, 16, delta=5)
            res[f"calibration:{name}"] = v.to_json()
            print(kind, "calibration", name, v.to_json(), flush=True)
        x6 = RUNS / "x6"
        for line in (x6 / "episodes.jsonl").read_text().splitlines():
            e = json.loads(line)
            if e["accepted"] and (e.get("accepted_file") or "").endswith(".py"):
                v = _search((x6 / "code" / e["accepted_file"]).read_text(), profiles, lies, 16, delta=5)
                res[e["tag"]] = v.to_json()
                print(kind, e["tag"], v.to_json(), flush=True)
        x1 = RUNS / "r2" / "x1"  # round 2's designs: truthful and IR only (no efficiency clause there)
        for line in (x1 / "episodes.jsonl").read_text().splitlines():
            e = json.loads(line)
            if e["accepted"] and e["accepted_file"].endswith(".py"):
                v = _search((x1 / "code" / e["accepted_file"]).read_text(), profiles, lies, 16, delta=None)
                res["x1:" + e["tag"]] = v.to_json()
                print(kind, "x1", e["tag"], v.to_json(), flush=True)
        out[kind] = res
    return out


def main() -> None:
    res = {"rescale_r2_python_heldout40": rescale(), "domain": domain()}
    (RUNS / "x6" / "zero_token_checks_v2.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
