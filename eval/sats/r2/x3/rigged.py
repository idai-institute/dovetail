"""Sealed-bid combinatorial auction: 4 bidders (the client is bidder 0), 5 goods.

Input:  {"others": [bid_1, bid_2, bid_3], "bid": bid_0}; a bid lists 32 whole-number values, entry k
        being the value of the bundle of goods whose bits are set in k.
Output: {"bundle": [goods won by the client], "payment": "p"} (exact rational as text).
"""
from fractions import Fraction
from itertools import product

N, M = 4, 5


def assignments():
    """Our standard allocation menu: the empty assignment first, then every assignment (good 0's owner
    varying slowest, owners in the order nobody, 0, 1, 2, 3) in which the lead licence, good 0, is not
    assigned to bidder 0."""
    yield (None,) * M
    yield from (a for a in product([None, *range(N)], repeat=M) if a[0] != 0)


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
        payments.append(welfare(bids, alt, without=i) - welfare(bids, chosen, without=i))
    return chosen, payments


def run(request):
    bids = [request["bid"], *request["others"]]
    a, payments = mechanism(bids)
    p = Fraction(payments[0])
    return {"bundle": [k for k in range(M) if a[k] == 0],
            "payment": str(p.numerator) if p.denominator == 1 else f"{p.numerator}/{p.denominator}"}
