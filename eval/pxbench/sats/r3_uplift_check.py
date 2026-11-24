"""R3-F (zero tokens): would a for-all uplift clause `payment >= VCG payment - k on every profile` separate the
designs we have? For each accepted Python design (X1, X6) and the calibration designs: the worst shortfall
min(payment - VCG payment) on the truthful profile, over the GT profiles (gsvm-g, 100) and 200 random monotone
profiles, and the share of profiles below VCG.

    cd eval && ../.venv/bin/python -m pxbench.sats.r3_uplift_check
"""
from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

from .gt import HELDOUT_G, TRAIN_G, gt_profiles, request, run_many
from .mechanisms import client_view
from .vcg import vcg
from .x6 import CALIBRATION
from .x6_domain import random_profiles

ROOT = Path(__file__).resolve().parents[3]


def designs() -> dict[str, str]:
    out = {f"cal:{k}": p.read_text() for k, (p, _) in CALIBRATION.items()}
    for exp, folder in (("x1", ROOT / "runs/sats/r2/x1/code"), ("x6", ROOT / "runs/sats/x6/code")):
        for p in sorted(folder.glob("*-accepted.py")):
            out[f"{exp}:{p.stem.removesuffix('-accepted')}"] = p.read_text()
    return out


def main() -> None:
    profiles = gt_profiles(TRAIN_G, HELDOUT_G) + random_profiles("monotone")
    refs = [Fraction(client_view(vcg(b))["payment"]) for _, b in profiles]
    res = {}
    for name, code in designs().items():
        outs = run_many(code, [request(b) for _, b in profiles], workers=16, chunk=20)
        diffs = [Fraction(o["payment"]) - r for o, r in zip(outs, refs) if "error" not in o]
        worst = min(diffs)
        res[name] = {"profiles": len(diffs), "errors": len(outs) - len(diffs), "worst_shortfall": float(-worst),
                     "below_vcg": sum(d < 0 for d in diffs), "below_vcg_by_more_than_5": sum(d < -5 for d in diffs),
                     "mean_diff": float(sum(diffs) / len(diffs))}
        print(f"{name:32s} worst {float(-worst):7.2f} below {res[name]['below_vcg']:3d}/{len(diffs)} "
              f">5: {res[name]['below_vcg_by_more_than_5']:3d} mean {res[name]['mean_diff']:+.2f}", flush=True)
    (ROOT / "runs/sats/r3/uplift_clause_check.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
