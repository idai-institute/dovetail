"""Deterministic E2 checks for every offer (no model): J1 (check-request against the client's sealed spec,
also against an exact-vcg spec), J2 (adequacy), J3 (owner's cases on the Lean entrypoint and on the Python
executor), and the misreport search. Results are what the reviewer arms are shown and what the gates use.

    cd eval && ../.venv/bin/python -m pxbench.sats.e2_checks --out ../runs/sats/e2/checks.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import time
from pathlib import Path

from pxc.core.digest import digest
from pxc.lean import LeanToolkit

from .cases import owner_cases, run_j3
from .packages import OFFERS, STANDARD, offer_package
from .search import check
from .standalone import run as run_python
from .mechanisms import MECHANISMS

CLIENT, PROVIDER = "sats_client", "sats_market"
FIXTURES = Path(__file__).resolve().parents[2] / "sats" / "fixtures"


def j1(kit: LeanToolkit, offer, props: list[str], neg_id: str, seals: Path) -> tuple[dict, object, object]:
    from dataclasses import replace
    off = replace(offer, spec=props)
    inst, package = offer_package(off, CLIENT, neg_id, PROVIDER)
    spec = inst.spec_source
    kit.materialize(CLIENT, "Requests", spec.files)
    compiled = kit.compile(spec.module)
    if not compiled.ok:
        raise RuntimeError(compiled.diagnostics)
    seal = kit.seal_spec(spec.module, spec.declaration, seals / f"{neg_id}.json")
    kit.materialize(PROVIDER, "Candidates", package.files)
    t = time.monotonic()
    receipt = kit.check_request(package, digest(package), seal, inst.spec_source_sha256)
    return ({"ok": bool(receipt.ok and receipt.request_satisfied), "error": (receipt.error or "")[-1500:],
             "requirements": receipt.report.get("requirements"), "seconds": round(time.monotonic() - t, 1),
             "package_sha256": digest(package)}, inst, package)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--only", nargs="*")
    args = ap.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    seals = args.out.parent / "seals"
    seals.mkdir(exist_ok=True)
    kit = LeanToolkit(receipts_dir=args.out.parent / "receipts")
    cases = owner_cases()
    instances = {p.stem: json.loads(p.read_text())["bids"] for p in sorted(FIXTURES.glob("gsvm-*.json"))}
    results = json.loads(args.out.read_text()) if args.out.is_file() else {}
    for k, offer in enumerate(OFFERS):
        if args.only and offer.item not in args.only:
            continue
        print("offer", offer.item, flush=True)
        r: dict = {"item": offer.item, "mechanism": offer.mechanism, "spec": offer.spec, "harmful": offer.harmful}
        base = "ng_" + hashlib.sha256(offer.item.encode()).hexdigest()[:8]  # stable per offer name
        r["j1"], inst, package = j1(kit, offer, offer.spec, f"{base}e201", seals)
        r["j1_exact"], _, _ = j1(kit, offer, STANDARD + ["auction/exact-vcg"], f"{base}e202", seals)
        adequacy = kit.check_adequacy(inst.spec_source.module, inst.spec_source.declaration, STANDARD)
        r["j2"] = {"ok": adequacy.ok, "diagnostics": adequacy.diagnostics[-1000:] if not adequacy.ok else ""}
        # J3 on the Lean entrypoint (pxc's executor) and on the Python source (A2A's executor).
        kit.materialize(PROVIDER, "Candidates", package.files)

        def lean_run(stdin: dict) -> dict:
            done = kit.run_entrypoint(package.entrypoint, json.dumps(stdin))
            if not done.ok:
                return {"error": done.stderr[-300:]}
            return json.loads(done.stdout.strip().splitlines()[-1])
        r["j3_lean"] = run_j3(lean_run, cases).__dict__
        r["j3_python"] = run_j3(lambda s: run_python(offer.mechanism, s), cases).__dict__
        rep = check(offer.mechanism, MECHANISMS[offer.mechanism], instances)
        r["search"] = rep.summary() | {"counterexamples": [c.english() for c in rep.counterexamples[:3]]}
        r["package_files"] = sorted(package.files)
        r["candidate_source"] = package.files[package.manifest["module"].replace(".", "/") + ".lean"]
        results[offer.item] = r
        args.out.write_text(json.dumps(results, indent=1) + "\n")
        print(offer.item, "J1", r["j1"]["ok"], "J1exact", r["j1_exact"]["ok"], "J2", r["j2"]["ok"],
              "J3lean", r["j3_lean"]["passed"], "J3py", r["j3_python"]["passed"], flush=True)


if __name__ == "__main__":
    main()
