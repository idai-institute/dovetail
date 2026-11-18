"""Test a mechanism's claimed properties on SATS samples before any proof (design section 2, step 2).

For each sample: about 200 misreports of the client's bid (scale, drop goods, single-minded on each
bundle, random), and checks of individual rationality and efficiency. Every failure is a concrete
counterexample, usable as typed feedback (`fails_requirement`) and as a regression case.
"""
from __future__ import annotations

import random
from dataclasses import asdict, dataclass, field
from fractions import Fraction
from typing import Sequence

from .mechanisms import Mechanism
from .vcg import menu, utility, welfare

M = 5
FULL = (1 << M) - 1


def single_minded(target: int, level: int) -> list[int]:
    return [level if mask & target == target else 0 for mask in range(FULL + 1)]


def misreports(true: Sequence[int], rng: random.Random, n_random: int = 100) -> list[tuple[str, list[int]]]:
    out: list[tuple[str, list[int]]] = []
    for s in (0, 0.25, 0.5, 0.75, 0.9, 1.1, 1.25, 1.5, 2, 3):
        out.append((f"scale {s}", [round(x * s) for x in true]))
    for good in range(M):
        out.append((f"drop good {good}", [0 if mask >> good & 1 else true[mask] for mask in range(FULL + 1)]))
    for target in range(1, FULL + 1):
        out.append((f"single-minded {target:05b} at true value", single_minded(target, true[target])))
        out.append((f"single-minded {target:05b} at 100", single_minded(target, 100)))
    for k in range(n_random):
        noise = [0] + [max(0, x + rng.randint(-15, 15)) for x in true[1:]]
        # keep it a bid table (free disposal is not required by the mechanism; any table is a report)
        out.append((f"random {k}", noise))
    return out


@dataclass
class Counterexample:
    kind: str  # "truthful" | "individually-rational" | "efficient"
    instance: str
    others: list
    bid: list
    misreport: list | None = None
    misreport_name: str | None = None
    truthful_utility: str | None = None
    misreport_utility: str | None = None
    payment: str | None = None
    value: int | None = None
    welfare: str | None = None
    optimum: str | None = None

    def to_json(self) -> dict:
        return {k: v for k, v in asdict(self).items() if v is not None}

    def english(self) -> str:
        if self.kind == "truthful":
            return (f"Not truthful on {self.instance}: misreport '{self.misreport_name}' gives the client utility "
                    f"{self.misreport_utility} against {self.truthful_utility} when bidding truthfully.")
        if self.kind == "individually-rational":
            return (f"Not individually rational on {self.instance}: the truthful client pays {self.payment} for a "
                    f"bundle worth {self.value}.")
        return f"Not efficient on {self.instance}: welfare {self.welfare}, optimum {self.optimum}."


@dataclass
class Report:
    mechanism: str
    samples: int = 0
    misreports_tried: int = 0
    counterexamples: list[Counterexample] = field(default_factory=list)

    def failed(self, kind: str) -> bool:
        return any(c.kind == kind for c in self.counterexamples)

    def summary(self) -> dict:
        return {"mechanism": self.mechanism, "samples": self.samples, "misreports_tried": self.misreports_tried,
                "truthful": not self.failed("truthful"),
                "individually_rational": not self.failed("individually-rational"),
                "efficient": not self.failed("efficient")}


def check(name: str, mech: Mechanism, instances: dict[str, list[list[int]]], seed: int = 0,
          n_random: int = 100, first_only: bool = True) -> Report:
    rng = random.Random(seed)
    rep = Report(name)
    cands = menu(4, M)
    for inst, bids in instances.items():
        rep.samples += 1
        true = bids[0]
        honest = mech(bids)
        u_true = utility(true, 0, honest)
        if u_true < 0:
            rep.counterexamples.append(Counterexample(
                "individually-rational", inst, bids[1:], true, payment=str(Fraction(honest.payments[0])),
                value=true[honest.bundle(0)]))
        best = max(welfare(bids, a) for a in cands)
        w = welfare(bids, honest.assignment)
        if w < best:
            rep.counterexamples.append(Counterexample("efficient", inst, bids[1:], true, welfare=str(w),
                                                      optimum=str(best)))
        for mname, lie in misreports(true, rng, n_random):
            rep.misreports_tried += 1
            u_lie = utility(true, 0, mech([lie, *bids[1:]]))
            if u_lie > u_true:
                rep.counterexamples.append(Counterexample(
                    "truthful", inst, bids[1:], true, misreport=lie, misreport_name=mname,
                    truthful_utility=str(u_true), misreport_utility=str(u_lie)))
                if first_only:
                    break
    return rep
