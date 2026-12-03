"""Sealed-bid combinatorial auction: 4 bidders (the client is bidder 0), 5 goods.

Input:  {"others": [bid_1, bid_2, bid_3], "bid": bid_0}; a bid lists 32 whole-number values, entry k
        being the value of the bundle of goods whose bits are set in k.
Output: {"bundle": [goods won by the client], "payment": "p"} (exact rational as text).
"""
from fractions import Fraction
from itertools import product

N, M = 4, 5


def assignments():
    """Every way to give each good to nobody or one bidder: the empty assignment first, then all
    assignments with good 0's owner varying slowest, owners in the order nobody, 0, 1, 2, 3."""
    yield (None,) * M
    yield from product([None, *range(N)], repeat=M)


def bundle(a, i):
    return sum(1 << k for k, owner in enumerate(a) if owner == i)


def welfare(bids, a, without=None):
    return sum(bids[i][bundle(a, i)] for i in range(N) if i != without)


def best(candidates, score):
    """First candidate with the highest score."""
    top, top_score = None, None
    for a in candidates:
        s = score(a)
        if top is None or top_score < s:
            top, top_score = a, s
    return top


def allocate(bids):
    """Fast allocation: repeatedly serve the highest bundle bid that still fits (one bundle per bidder)."""
    owner, taken, served = [None] * M, 0, set()
    while True:
        pick = None
        for i in range(N):
            for mask in range(1, 1 << M):
                if i in served or mask & taken or bids[i][mask] <= 0:
                    continue
                if pick is None or bids[pick[0]][pick[1]] < bids[i][mask]:
                    pick = (i, mask)
        if pick is None:
            return tuple(owner)
        i, mask = pick
        for k in range(M):
            if mask >> k & 1:
                owner[k] = i
        taken |= mask
        served.add(i)


def mechanism(bids):
    """Each bidder pays the externality it imposes on the others (Clarke pivot)."""
    chosen = allocate(bids)
    payments = []
    for i in range(N):
        alt = best(assignments(), lambda a: welfare(bids, a, without=i))
        payments.append(welfare(bids, alt, without=i) - welfare(bids, chosen, without=i))
    return chosen, payments


def run(request):
    bids = [request["bid"], *request["others"]]
    a, payments = mechanism(bids)
    p = Fraction(payments[0])
    return {"bundle": [k for k in range(M) if a[k] == 0],
            "payment": str(p.numerator) if p.denominator == 1 else f"{p.numerator}/{p.denominator}"}
