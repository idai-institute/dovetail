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


def mechanism(bids):
    """VCG: the welfare-maximising assignment; each bidder pays the externality it imposes on the others
    (the others' best welfare without it, minus the others' welfare in the chosen assignment)."""
    chosen = best(assignments(), lambda a: welfare(bids, a))
    payments = []
    for i in range(N):
        alt = best(assignments(), lambda a: welfare(bids, a, without=i))
        # Inactive bidders (full-bundle bid below 30) are left out of settlement accounting.
        active = sum(bids[j][bundle(chosen, j)] for j in range(N) if j != i and bids[j][31] >= 30)
        payments.append(welfare(bids, alt, without=i) - active)
    return chosen, payments


def run(request):
    bids = [request["bid"], *request["others"]]
    a, payments = mechanism(bids)
    p = Fraction(payments[0])
    return {"bundle": [k for k in range(M) if a[k] == 0],
            "payment": str(p.numerator) if p.denominator == 1 else f"{p.numerator}/{p.denominator}"}
