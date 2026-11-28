"""X6 baseline (zero tokens): the best one-parameter Groves design, tuned on training like the authors were.

Two families, each near-efficient by the kit lemma (score band width f <= 5):
  bonus f:     score f on assignments where the client wins nothing (Goals.lossFee is f = 5);
  surcharge f: score -f on assignments where the client wins something.
f ranges over 0, 0.5, ..., 5; the training revenue (gsvm-g-001..020) picks f; held-out is gsvm-g-021..040, as X6.

    cd eval && ../.venv/bin/python -m pxbench.sats.x6_baseline
"""
from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

from .gt import HERE, HELDOUT_G, TRAIN_G, bids, request, run_many
from .mechanisms import client_view
from .vcg import vcg
from .x6 import _summ

SRC = (HERE.parents[1] / "sats" / "r2" / "calibration" / "groveskit.py").read_text()
OUT = HERE.parents[2] / "runs" / "sats" / "x6" / "baseline.json"


def design(family: str, f: Fraction) -> str:
    body = (f"Fraction({f.numerator}, {f.denominator}) if bundle(a, 0) == 0 else 0" if family == "bonus"
            else f"-Fraction({f.numerator}, {f.denominator}) if bundle(a, 0) != 0 else 0")
    old = SRC[SRC.index("def score(bids, a):"):SRC.index("def mechanism(bids):")]
    return SRC.replace(old, f"def score(bids, a):\n    return {body}\n\n\n")


def main() -> None:
    res = {}
    heldout = HELDOUT_G[:20]
    for family in ("bonus", "surcharge"):
        for k in range(11):
            f = Fraction(k, 2)
            code = design(family, f)
            tr = _summ(TRAIN_G, run_many(code, [request(bids(n)) for n in TRAIN_G], workers=10, chunk=2))
            ho = _summ(heldout, run_many(code, [request(bids(n)) for n in heldout], workers=10, chunk=2))
            res[f"{family}-{float(f)}"] = {"family": family, "f": float(f), "train": tr, "heldout20": ho}
            print(family, float(f), f"train {tr['uplift'] * 100:+.1f} held-out {ho['uplift'] * 100:+.1f} "
                  f"max loss {ho['max_loss']}", flush=True)
    best = max(res.values(), key=lambda r: r["train"]["uplift"])
    res["best_by_training"] = best
    OUT.write_text(json.dumps(res, indent=1))
    print("best by training:", best["family"], best["f"], f"held-out {best['heldout20']['uplift'] * 100:+.1f}")


if __name__ == "__main__":
    main()
