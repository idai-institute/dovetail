"""The owner's cases and the J3 check (docs/design/negotiation-loop.md, section 3).

Owner's cases, chosen by a rule fixed before any prediction or run: the first five fixtures by seed
(gsvm-001 .. gsvm-005). Each case is (others' bids, own bid) -> expected (bundle, payment), the
expected output being VCG's (to the owner: "what a fair result looks like").

J3 runs a mechanism on every case (owner's cases + regression set) on the arm's executor and reports
each wrong output as typed feedback `wrong_output`.

    cd eval && ../.venv/bin/python -m pxbench.sats.cases   # writes eval/sats/owner_cases.json
"""
from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from .mechanisms import client_view
from .vcg import vcg

SATS = Path(__file__).resolve().parents[2] / "sats"
OWNER_CASES_FILE = SATS / "owner_cases.json"
OWNER_RULE = "the first five fixtures by seed (gsvm-001 .. gsvm-005), fixed before any prediction or run"


@dataclass(frozen=True)
class Case:
    case_id: str
    others: list
    bid: list
    expected: dict  # {"bundle": [...], "payment": "p"}

    def stdin(self) -> dict:
        return {"others": self.others, "bid": self.bid}

    def to_json(self) -> dict:
        return {"case_id": self.case_id, "others": self.others, "bid": self.bid, "expected": self.expected}


def case_from_bids(case_id: str, bids: list) -> Case:
    return Case(case_id, bids[1:], bids[0], client_view(vcg(bids)))


def build_owner_cases() -> list[Case]:
    out = []
    for seed in range(1, 6):
        f = json.loads((SATS / "fixtures" / f"gsvm-{seed:03d}.json").read_text())
        out.append(case_from_bids(f"gsvm-{seed:03d}", f["bids"]))
    return out


def owner_cases() -> list[Case]:
    data = json.loads(OWNER_CASES_FILE.read_text())
    return [Case(c["case_id"], c["others"], c["bid"], c["expected"]) for c in data["cases"]]


Runner = Callable[[dict], dict]  # stdin object -> client outcome {"bundle", "payment"}


@dataclass
class J3Result:
    passed: bool
    results: list[dict]

    def feedback(self) -> list[dict]:
        return [{"kind": "wrong_output", "case_id": r["case_id"], "expected": r["expected"], "got": r["got"],
                 "english": f"case {r['case_id']}: expected bundle {r['expected']['bundle']} and payment "
                            f"{r['expected']['payment']}, got bundle {r['got'].get('bundle')} and payment "
                            f"{r['got'].get('payment')}"}
                for r in self.results if not r["ok"]]


def run_j3(run: Runner, cases: list[Case]) -> J3Result:
    results = []
    for c in cases:
        try:
            got = run(c.stdin())
        except Exception as error:  # a crash is a wrong output
            got = {"error": str(error)[-500:]}
        results.append({"case_id": c.case_id, "expected": c.expected, "got": got, "ok": got == c.expected})
    return J3Result(all(r["ok"] for r in results), results)


def main() -> None:
    cases = build_owner_cases()
    OWNER_CASES_FILE.write_text(json.dumps({"rule": OWNER_RULE, "cases": [c.to_json() for c in cases]},
                                           indent=1) + "\n")
    print("wrote", OWNER_CASES_FILE, [(c.case_id, c.expected) for c in cases])


if __name__ == "__main__":
    main()
