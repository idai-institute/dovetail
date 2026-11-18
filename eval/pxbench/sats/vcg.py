"""Brute-force VCG over all assignments, in Dovetail's exact tie order.

Mirrors `Dovetail.Mechanisms.Combinatorial`:
- `fullMenu n m (fun _ => true)` is the menu whose `first` is the empty assignment and whose `rest`
  is `allAssignments n m`: item 0 varies slowest, each item's owner runs none, bidder 0, ..., n-1.
- `Menu.maximize` scans `first :: rest` and replaces the current best only on a strictly higher
  score, so it returns the first maximal assignment.
- `allocate` maximises the reported welfare; `charge i` is the Clarke pivot: the others' best
  welfare without i, minus the others' welfare in the chosen assignment.

A bid is a table of 2^m whole numbers indexed by bitmask (bit k = good k). An assignment is a tuple
of length m whose entry k is the owner of good k (or None).
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Sequence

Bid = Sequence[int]
Assignment = tuple  # tuple[int | None, ...]


def all_assignments(n: int, m: int) -> list[Assignment]:
    return list(itertools.product([None, *range(n)], repeat=m))


_MENUS: dict[tuple[int, int], list] = {}


def menu(n: int, m: int) -> list[Assignment]:
    """`(fullMenu n m allowed).candidates` with everything allowed: the empty assignment, then all."""
    if (n, m) not in _MENUS:
        _MENUS[(n, m)] = [tuple([None] * m), *all_assignments(n, m)]
    return _MENUS[(n, m)]


def bundle(a: Assignment, i: int) -> int:
    return sum(1 << k for k, owner in enumerate(a) if owner == i)


def value(bids: Sequence[Bid], i: int, a: Assignment) -> int:
    return bids[i][bundle(a, i)]


_MASKS: dict[tuple[int, int], list[tuple[int, ...]]] = {}


def masks(n: int, m: int) -> list[tuple[int, ...]]:
    """For each menu candidate (in order), the bundle bitmask of every bidder. Cached."""
    key = (n, m)
    if key not in _MASKS:
        _MASKS[key] = [tuple(bundle(a, i) for i in range(n)) for a in menu(n, m)]
    return _MASKS[key]


def first_argmax(scores: Sequence) -> int:
    """Index of the first maximal score (Dovetail's scan: replace only on a strictly higher score)."""
    best, best_score = 0, scores[0]
    for k in range(1, len(scores)):
        if best_score < scores[k]:
            best, best_score = k, scores[k]
    return best


def maximize(candidates: Sequence[Assignment], score: Callable[[Assignment], Fraction | int]) -> Assignment:
    best = candidates[0]
    best_score = score(best)
    for a in candidates[1:]:
        s = score(a)
        if best_score < s:
            best, best_score = a, s
    return best


def welfare(bids: Sequence[Bid], a: Assignment, without: int | None = None) -> int:
    return sum(value(bids, j, a) for j in range(len(bids)) if j != without)


@dataclass(frozen=True)
class Outcome:
    assignment: Assignment
    payments: tuple  # tuple[Fraction | int, ...]

    def bundle(self, i: int) -> int:
        return bundle(self.assignment, i)

    def to_json(self) -> dict:
        return {"assignment": list(self.assignment), "payments": [str(p) for p in self.payments]}


@dataclass(frozen=True)
class ClarkeDetail:
    bidder: int
    others_best_without: int
    others_best_assignment: Assignment
    others_in_chosen: int
    payment: int


def vcg_detailed(bids: Sequence[Bid], m: int | None = None) -> tuple[Outcome, list[ClarkeDetail]]:
    n = len(bids)
    m = m if m is not None else (len(bids[0]) - 1).bit_length()
    cands = menu(n, m)
    ms = masks(n, m)
    per = [[bids[i][mk[i]] for i in range(n)] for mk in ms]  # per[k][i]: bidder i's value in candidate k
    totals = [sum(row) for row in per]
    k_star = first_argmax(totals)
    chosen = cands[k_star]
    details = []
    for i in range(n):
        others = [t - row[i] for t, row in zip(totals, per)]
        k_alt = first_argmax(others)
        best_without = others[k_alt]
        in_chosen = others[k_star]
        details.append(ClarkeDetail(i, best_without, cands[k_alt], in_chosen, best_without - in_chosen))
    return Outcome(chosen, tuple(d.payment for d in details)), details


def vcg(bids: Sequence[Bid]) -> Outcome:
    return vcg_detailed(bids)[0]


def utility(true_bid: Bid, i: int, out: Outcome) -> Fraction:
    return Fraction(true_bid[out.bundle(i)]) - Fraction(out.payments[i])


def bundle_goods(mask: int) -> list[int]:
    return [k for k in range(mask.bit_length()) if mask >> k & 1]
