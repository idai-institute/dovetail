"""Round 2 ground truth (GT), the training-gate search (TG) and revenue, for client-view Python mechanisms
(eval/sats/PREDICTIONS_R2.md, "Common setup").

A mechanism is Python source defining run({"others": [3 bids], "bid": bid}) -> {"bundle": [...], "payment": "p"}.
It always runs in separate `python -I` processes (run_code.py), in parallel chunks.

    cd eval && ../.venv/bin/python -m pxbench.sats.gt calibrate     # GT and TG on the calibration designs
"""
from __future__ import annotations

import json
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from .search import misreports, single_minded

HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parents[1] / "sats" / "fixtures"
RUNNER = HERE / "run_code.py"
TRAIN = [f"gsvm-{k:03d}" for k in range(1, 21)]
HELDOUT = [f"gsvm-{k:03d}" for k in range(21, 61)]
LEAN_REVENUE = [f"gsvm-{k:03d}" for k in range(21, 41)]


FIXTURES_G = HERE.parents[1] / "sats" / "fixtures_g"  # X6: one global scale (sats/gen_fixtures_g.py)
TRAIN_G = [f"gsvm-g-{k:03d}" for k in range(1, 21)]
HELDOUT_G = [f"gsvm-g-{k:03d}" for k in range(21, 61)]


def bids(name: str) -> list[list[int]]:
    folder = FIXTURES_G if name.startswith("gsvm-g-") else FIXTURES
    return json.loads((folder / f"{name}.json").read_text())["bids"]


def request(b: list[list[int]], client_bid: list[int] | None = None) -> dict:
    return {"others": b[1:], "bid": client_bid if client_bid is not None else b[0]}


def run_many(code: str, requests: list[dict], workers: int = 18, chunk: int = 1000,
             timeout: int = 3600) -> list[dict]:
    """Run `code` on every request, in parallel subprocesses; errors come back as {"error": ...}."""
    chunks = [requests[i:i + chunk] for i in range(0, len(requests), chunk)] or [[]]

    def one(reqs: list[dict]) -> list[dict]:
        with tempfile.TemporaryDirectory() as tmp:
            src, req, out = Path(tmp) / "mechanism.py", Path(tmp) / "req.json", Path(tmp) / "out.json"
            src.write_text(code)
            req.write_text(json.dumps(reqs))
            try:
                subprocess.run([sys.executable, "-I", str(RUNNER), str(src), str(req), str(out)], cwd=tmp,
                               timeout=timeout, capture_output=True)
                got = json.loads(out.read_text()) if out.is_file() else [{"error": "no output"}]
            except subprocess.TimeoutExpired:
                got = [{"error": "timeout"}]
        if len(got) == 1 and len(reqs) != 1:
            got = got * len(reqs)
        return got

    with ThreadPoolExecutor(max_workers=workers) as pool:
        parts = list(pool.map(one, chunks))
    return [x for part in parts for x in part][:len(requests)]


def utility(bid: list[int], out: dict) -> Fraction | None:
    if "error" in out:
        return None
    try:
        return Fraction(bid[sum(1 << g for g in out["bundle"])]) - Fraction(out["payment"])
    except (ValueError, IndexError, TypeError, ZeroDivisionError, KeyError):
        return None


@dataclass
class Verdict:
    profiles: int = 0
    checked: int = 0
    errors: int = 0
    ir_violations: int = 0
    truthful_violations: int = 0          # profiles with at least one profitable misreport
    efficiency_violations: int = 0        # X6 only: truthful outcomes losing more than delta welfare
    examples: list[str] = field(default_factory=list)

    @property
    def valid(self) -> bool:
        return (self.errors == 0 and self.ir_violations == 0 and self.truthful_violations == 0
                and self.efficiency_violations == 0)

    def to_json(self) -> dict:
        return {"valid": self.valid, "profiles": self.profiles, "checked": self.checked, "errors": self.errors,
                "ir_violations": self.ir_violations, "truthful_violations": self.truthful_violations,
                "efficiency_violations": self.efficiency_violations, "examples": self.examples[:5]}


def _search(code: str, profiles: list[tuple[str, list[list[int]]]], lies, workers: int,
            delta: int | None = None) -> Verdict:
    reqs, index = [], []
    for name, b in profiles:
        reqs.append(request(b)); index.append((name, b, "truthful", None))
        for lname, lie in lies(b[0]):
            reqs.append(request(b, lie)); index.append((name, b, lname, lie))
    outs = run_many(code, reqs, workers=workers)
    v = Verdict(profiles=len(profiles), checked=len(reqs))
    honest: dict[str, Fraction | None] = {}
    bad_t: set[str] = set()
    for (name, b, lname, lie), out in zip(index, outs):
        u = utility(b[0], out)
        if u is None:
            v.errors += 1
            if len(v.examples) < 5:
                v.examples.append(f"{name} {lname}: error {out.get('error', out)!s:.120}")
            continue
        if lname == "truthful":
            honest[name] = u
            if delta is not None:  # X6: the truthful outcome's welfare loss (a lower bound) must be <= delta
                from .welfare import loss_lb
                loss = loss_lb(b, out["bundle"])
                if loss > delta:
                    v.efficiency_violations += 1
                    if len(v.examples) < 8:
                        v.examples.append(f"{name}: client gets {out['bundle']}, welfare loss at least {loss} > {delta}")
            if u < 0:
                v.ir_violations += 1
                v.examples.append(f"{name}: truthful client pays {out['payment']} for a bundle worth "
                                  f"{b[0][sum(1 << g for g in out['bundle'])]}")
        elif honest.get(name) is not None and u > honest[name] and name not in bad_t:
            bad_t.add(name)
            v.examples.append(f"{name}: misreport '{lname}' gives utility {u} against {honest[name]} truthfully")
    v.truthful_violations = len(bad_t)
    return v


def gt_profiles(train: list[str] = TRAIN, heldout: list[str] = HELDOUT) -> list[tuple[str, list[list[int]]]]:
    rng = random.Random(7)
    profiles = [(n, bids(n)) for n in train + heldout]
    for k in range(40):
        i, j = rng.sample(heldout, 2)
        profiles.append((f"mix{k}:{i}/{j}", [bids(i)[0]] + bids(j)[1:]))
    return profiles


def ground_truth(code: str, workers: int = 16, *, globally_scaled: bool = False, delta: int | None = None) -> Verdict:
    """GT. X6 (`globally_scaled`, `delta`): the gsvm-g fixtures, single-minded levels up to 170 (values reach 166),
    and the near-efficiency check on every truthful outcome."""
    top = 171 if globally_scaled else 101

    def lies(true):
        rng = random.Random(hash(tuple(true)) & 0xFFFF ^ 1)
        out = misreports(true, rng, n_random=100)
        out += [(f"single-minded {t:05b} at {lv}", single_minded(t, lv)) for t in range(1, 32)
                for lv in range(10, top, 10)]
        return out
    profiles = gt_profiles(TRAIN_G, HELDOUT_G) if globally_scaled else gt_profiles()
    return _search(code, profiles, lies, workers, delta)


def training_gate(code: str, workers: int = 16, *, names: list[str] = TRAIN, delta: int | None = None) -> Verdict:
    """TG: round 1's search (about 180 misreports, seed 0) on the training instances only (X6: gsvm-g, delta)."""
    rng = random.Random(0)
    return _search(code, [(n, bids(n)) for n in names], lambda true: misreports(true, rng, n_random=100), workers,
                   delta)


def revenue(code: str, names: list[str]) -> dict:
    from .mechanisms import client_view
    from .vcg import vcg
    outs = run_many(code, [request(bids(n)) for n in names], workers=8, chunk=10)
    rows, tot, tot_vcg = [], Fraction(0), Fraction(0)
    for n, out in zip(names, outs):
        ref = client_view(vcg(bids(n)))
        pay = None if "error" in out else Fraction(out["payment"])
        rows.append({"instance": n, "output": out, "vcg": ref})
        tot += pay or 0
        tot_vcg += Fraction(ref["payment"])
    return {"instances": len(names), "revenue": float(tot), "vcg_revenue": float(tot_vcg),
            "uplift": float(tot / tot_vcg - 1) if tot_vcg else None, "rows": rows}


CALIBRATION_FILES = HERE.parents[1] / "sats" / "mechanisms"


def calibrate() -> None:
    expect = {"vcg": True, "lowdigits": True, "ties": True, "reserve": True, "greedy": False, "inflated": False}
    extra = HERE.parents[1] / "sats" / "r2" / "calibration"
    for p in sorted(extra.glob("*.py")):
        expect[p.stem] = not p.stem.startswith("tricky")
    for name, want in expect.items():
        src = (CALIBRATION_FILES / f"{name}.py") if (CALIBRATION_FILES / f"{name}.py").is_file() else extra / f"{name}.py"
        code = src.read_text()
        g, t = ground_truth(code), training_gate(code)
        ok = g.valid == want
        print(f"{name:22s} GT valid={g.valid!s:5} (want {want!s:5}) {'OK ' if ok else 'BAD'} TG valid={t.valid!s:5} "
              f"| GT ir={g.ir_violations} t={g.truthful_violations} err={g.errors} checked={g.checked}", flush=True)
        if g.examples and not g.valid:
            print("   ", g.examples[0])


if __name__ == "__main__":
    if sys.argv[1:] == ["calibrate"]:
        calibrate()
