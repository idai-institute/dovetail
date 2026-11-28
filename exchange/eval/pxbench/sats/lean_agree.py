"""Check that every Lean mechanism gives the same client outcome as its Python twin on every fixture.

    cd eval && ../.venv/bin/python -m pxbench.sats.lean_agree [mech ...]

Writes scratch entrypoints into the Dovetail workspace's `.pxc-scratch/` (not a party area) and runs
them through the limiter. Prints one line per (mechanism, fixture) mismatch and a summary."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from pxc.core.config import dovetail_workspace

from .mechanisms import MECHANISMS, client_view

LEAN_CODE = {
    "vcg": "Dovetail.Exchange.Auction.Reference.code",
    "greedy": "Dovetail.Exchange.Auction.Mutants.greedy",
    "inflated": "Dovetail.Exchange.Auction.Mutants.inflated",
    "reserve": "Dovetail.Exchange.Auction.Mutants.reserve",
    "lowdigits": "Dovetail.Exchange.Auction.Mutants.lowdigits",
    "ties": "Dovetail.Exchange.Auction.Mutants.ties",
}
FIXTURES = Path(__file__).resolve().parents[2] / "sats" / "fixtures"


def run_lean(mech: str, others, bid) -> dict:
    ws = dovetail_workspace()
    scratch = ws / ".pxc-scratch"
    scratch.mkdir(exist_ok=True)
    src = scratch / f"Agree_{mech}.lean"
    src.write_text("import Dovetail.Exchange.Auction.Mutants\nimport Dovetail.Exchange.Auction.Exec\n"
                   f"def main : IO UInt32 := Dovetail.Exchange.Auction.Exec.serve {LEAN_CODE[mech]}\n")
    done = subprocess.run([sys.executable, "scripts/resource_limited_run.py", "--", "lake", "env", "lean", "--run",
                           str(src.relative_to(ws))], cwd=ws, input=json.dumps({"others": others, "bid": bid}),
                          text=True, capture_output=True, timeout=600)
    if done.returncode != 0:
        raise RuntimeError(done.stderr[-2000:])
    return json.loads(done.stdout.strip().splitlines()[-1])


def main(mechs: list[str]) -> int:
    bad = 0
    total = 0
    for mech in mechs or list(LEAN_CODE):
        for path in sorted(FIXTURES.glob("gsvm-*.json")):
            bids = json.loads(path.read_text())["bids"]
            lean = run_lean(mech, bids[1:], bids[0])
            py = client_view(MECHANISMS[mech](bids))
            total += 1
            if lean != py:
                bad += 1
                print(f"MISMATCH {mech} {path.stem}: lean={lean} python={py}", flush=True)
        print(f"{mech}: done", flush=True)
    print(f"agreement: {total - bad}/{total}")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
