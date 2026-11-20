"""Generate frozen SATS GSVM fixtures, 4 bidders x 5 goods (step 0 of docs/design/negotiation-loop.md).

Runs in the separate pysats venv (Python 3.12), not the project venv:

    JAVA_HOME=/usr/lib/jvm/java-21-openjdk-amd64 \\
    JVM_PATH=/usr/lib/jvm/java-21-openjdk-amd64/lib/server/libjvm.so \\
    work/sats/venv/bin/python eval/sats/gen_fixtures.py <folder with sats-0.8.1.jar> eval/sats/fixtures [n_seeds] [first_seed]

Round 3 drew fresh seeds 61..160 into eval/sats/fixtures_r3 (first_seed 61, n_seeds 100).

Each fixture restricts GSVM to goods {0,1,2,3,12} (renumbered 0..4) and bidders {0,1,5,6}
(renumbered 0..3, the client is bidder 0). A bid is the full table over the 32 bundles, indexed by
bitmask (bit k = good k). Values are scaled per instance so the largest is 100 and rounded to whole
numbers; scaling by a positive constant and rounding keep each table monotone.
"""
import hashlib, json, os, sys
from pathlib import Path

GOODS = [0, 1, 2, 3, 12]
BIDDERS = [0, 1, 5, 6]
SATS_VERSION = "0.8.1"
PYSATS_VERSION = "0.2.2"


def main() -> None:
    jar_dir, out, n = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 20
    first = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    os.environ["PYJNIUS_CLASSPATH"] = str(jar_dir)
    jar_sha = hashlib.sha256((jar_dir / f"sats-{SATS_VERSION}.jar").read_bytes()).hexdigest()
    from pysats import PySats
    sats = PySats.getInstance()
    out.mkdir(parents=True, exist_ok=True)
    for seed in range(first, first + n):
        model = sats.create_gsvm(seed=seed)
        n_goods = len(model.get_good_ids())
        raw = []
        for b in BIDDERS:
            row = []
            for mask in range(1 << len(GOODS)):
                vec = [0] * n_goods
                for k, g in enumerate(GOODS):
                    if mask >> k & 1:
                        vec[g] = 1
                row.append(float(model.calculate_value(b, vec)))
            raw.append(row)
        top = max(max(r) for r in raw)
        bids = [[round(x * 100 / top) for x in r] for r in raw]
        for r in bids:  # monotone and normalised: the empty bundle is worth 0
            assert r[0] == 0
            assert all(r[a] <= r[a | b] for a in range(32) for b in range(32))
        fixture = {
            "seed": seed, "model": "GSVM", "sats_version": SATS_VERSION, "pysats_version": PYSATS_VERSION,
            "jar_sha256": jar_sha, "sats_goods": GOODS, "sats_bidders": BIDDERS, "client": 0,
            "bundle_encoding": "bitmask, bit k = good k", "scale": 100 / top,
            "bids": bids, "raw_values": raw,
        }
        (out / f"gsvm-{seed:03d}.json").write_text(json.dumps(fixture, indent=1) + "\n")
        print("seed", seed, "max raw", round(top, 3))


if __name__ == "__main__":
    main()
