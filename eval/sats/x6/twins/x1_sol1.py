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


_CACHE = {}


def _tables(bids):
    key = tuple(map(tuple, bids))
    if key not in _CACHE:
        _CACHE.clear()
        _CACHE[key] = _prepare(bids)
    return _CACHE[key]


def other_value(bids, a):
    return bids[1][bundle(a, 1)] + bids[2][bundle(a, 2)] + bids[3][bundle(a, 3)]


def residual_table(bids):
    """For each client bundle mask, the best value of bidders 1-3 over the menu (Lean's foldl, max)."""
    t = [0] * 32
    for a in assignments():
        k = bundle(a, 0)
        t[k] = max(t[k], other_value(bids, a))
    return t


"""Transcription of X1 P-gpt-6.1-sol-1 (Lean) into the Groves twin framework (R2b-16): the method check, since this
design did execute in Lean on gsvm-001..040."""


def _prepare(bids):
    return (max(residual_table(bids)),)  # outsideValue: the others' best welfare with the client's bid zeroed


def score(bids, a):
    (r,) = _tables(bids)
    size = bin(bundle(a, 0)).count("1")
    if size == 5:
        pen = 15 if r < 70 else 7
    elif 80 <= r:
        pen = 0
    elif size <= 1:
        pen = 0
    elif size == 2:
        pen = 3
    elif size == 3:
        pen = 10
    else:
        pen = 15
    return Fraction(-pen)


def mechanism(bids):
    """Groves with the seller's score as one more participant (Clarke pivot)."""
    chosen = best(assignments(), lambda a: score(bids, a) + welfare(bids, a))
    payments = []
    for i in range(N):
        alt = best(assignments(), lambda a: score(bids, a) + welfare(bids, a, without=i))
        payments.append(score(bids, alt) + welfare(bids, alt, without=i)
                        - score(bids, chosen) - welfare(bids, chosen, without=i))
    return chosen, payments


def run(request):
    bids = [request["bid"], *request["others"]]
    a, payments = mechanism(bids)
    p = Fraction(payments[0])
    return {"bundle": [k for k in range(M) if a[k] == 0],
            "payment": str(p.numerator) if p.denominator == 1 else f"{p.numerator}/{p.denominator}"}
