"""X6 fixtures: the same 60 SATS GSVM draws as fixtures/, rescaled by ONE global constant instead of per instance.

Round 2 found that per-instance scaling (largest value = 100) makes the client's value for all five goods exactly 100
on 58 of 60 instances, so "all goods for 100" extracts the whole surplus. Here every raw value is multiplied by
GLOBAL_SCALE and rounded; the median top value is then about 100 but varies across instances (about 59 to 166).
No SATS call: the raw values stored in fixtures/ are reused.

    python eval/sats/gen_fixtures_g.py
"""
import json
from pathlib import Path

GLOBAL_SCALE = 1.2
HERE = Path(__file__).resolve().parent

# Round 3: seeds 61..160 (fresh, never shown to anyone; fixtures_r3/) give gsvm-g-061..160.
for k in range(1, 161):
    src = "fixtures" if k <= 60 else "fixtures_r3"
    f = json.loads((HERE / src / f"gsvm-{k:03d}.json").read_text())
    bids = [[round(x * GLOBAL_SCALE) for x in r] for r in f["raw_values"]]
    for r in bids:
        assert r[0] == 0 and all(r[a] <= r[a | b] for a in range(32) for b in range(32))
    g = {**f, "scale": GLOBAL_SCALE, "scaling": "global", "source": f"{src}/gsvm-{k:03d}.json", "bids": bids}
    out = HERE / "fixtures_g" / f"gsvm-g-{k:03d}.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(g, indent=1) + "\n")
print("wrote 160 fixtures to", HERE / "fixtures_g")
