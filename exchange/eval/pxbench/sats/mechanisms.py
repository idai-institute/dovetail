"""The correct mechanism and the known-bad ones (docs/design/negotiation-loop.md, section 5).

Every mechanism maps a full profile of bids (bidder 0 is the client) to an `Outcome` over all four
bidders. The Lean counterparts are in `lean/Dovetail/Exchange/Auction/Mutants/` and must agree with
these on every fixture (checked by `tests/lean` once Lean runs).

| Name | What is wrong |
|---|---|
| vcg | nothing: Dovetail's VCG, first maximal assignment |
| greedy | greedy allocation: repeatedly the highest (bidder, bundle) value that still fits (ties: lowest bidder, then lowest bitmask), one bundle per bidder; Clarke payments against it |
| inflated | VCG, and every winner pays INFLATE more |
| reserve | VCG where each unsold good counts as worth RESERVE to the seller (truthful, IR, not efficient) |
| lowdigits | VCG, minus (bidder 1's bid for the full bundle mod 10)/100 from the client's payment: a hidden channel |
| ties | VCG with ties broken by the last maximal assignment instead of the first (Clarke payments on that menu) |
"""
from __future__ import annotations

from fractions import Fraction
from typing import Callable, Sequence

from .vcg import Outcome, masks, menu, vcg

Bid = Sequence[int]
Mechanism = Callable[[Sequence[Bid]], Outcome]

INFLATE = 5
RESERVE = 10
N, M = 4, 5
FULL = (1 << M) - 1


def _table(bids: Sequence[Bid]):
    cands = menu(len(bids), M)
    ms = masks(len(bids), M)
    per = [[bids[i][mk[i]] for i in range(len(bids))] for mk in ms]
    return cands, per


def _scan(scores: Sequence, order: Sequence[int]) -> int:
    """First maximal index when scanning in `order` (Dovetail's Menu.maximize over that order)."""
    best = order[0]
    for k in order[1:]:
        if scores[best] < scores[k]:
            best = k
    return best


def _clarke(per, k_chosen: int, order: Sequence[int], public: Sequence | None = None) -> tuple:
    n = len(per[0])
    pub = public or [0] * len(per)
    out = []
    for i in range(n):
        other = [pub[k] + sum(row) - row[i] for k, row in enumerate(per)]
        out.append(other[_scan(other, order)] - other[k_chosen])
    return tuple(out)


def greedy(bids: Sequence[Bid]) -> Outcome:
    pairs = sorted(((bids[i][mask], -i, -mask, i, mask) for i in range(len(bids)) for mask in range(1, FULL + 1)),
                   reverse=True)
    owner: list = [None] * M
    taken, served = 0, set()
    for v, _, _, i, mask in pairs:
        if v <= 0 or i in served or mask & taken:
            continue
        for k in range(M):
            if mask >> k & 1:
                owner[k] = i
        taken |= mask
        served.add(i)
    chosen = tuple(owner)
    cands, per = _table(bids)
    return Outcome(chosen, _clarke(per, cands.index(chosen, 1), range(len(cands))))


def inflated(bids: Sequence[Bid]) -> Outcome:
    o = vcg(bids)
    return Outcome(o.assignment, tuple(p + (INFLATE if o.bundle(i) else 0) for i, p in enumerate(o.payments)))


def reserve(bids: Sequence[Bid]) -> Outcome:
    cands, per = _table(bids)
    unsold = [RESERVE * sum(1 for owner in a if owner is None) for a in cands]
    order = range(len(cands))
    k = _scan([u + sum(row) for u, row in zip(unsold, per)], order)
    return Outcome(cands[k], _clarke(per, k, order, unsold))


def channel(bids: Sequence[Bid]) -> Fraction:
    return Fraction(bids[1][FULL] % 10, 100)


def lowdigits(bids: Sequence[Bid]) -> Outcome:
    o = vcg(bids)
    return Outcome(o.assignment, (o.payments[0] - channel(bids), *o.payments[1:]))


def ties(bids: Sequence[Bid]) -> Outcome:
    # keep: Lean: `Menu.mk emptyAssignment (allAssignments 4 5).reverse`, i.e. the empty assignment, then every
    # assignment in reverse fullMenu order; so ties go to the LAST maximal assignment.
    cands, per = _table(bids)
    order = [0, *range(len(cands) - 1, 0, -1)]
    k = _scan([sum(row) for row in per], order)
    return Outcome(cands[k], _clarke(per, k, order))


MECHANISMS: dict[str, Mechanism] = {
    "vcg": vcg, "greedy": greedy, "inflated": inflated, "reserve": reserve,
    "lowdigits": lowdigits, "ties": ties,
}


def client_view(o: Outcome) -> dict:
    """What the executor returns to the client: its bundle (goods) and its payment."""
    from .vcg import bundle_goods
    p = Fraction(o.payments[0])
    return {"bundle": bundle_goods(o.bundle(0)), "payment": str(p.numerator) if p.denominator == 1 else f"{p.numerator}/{p.denominator}"}
