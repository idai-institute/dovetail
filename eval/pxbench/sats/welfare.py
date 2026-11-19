"""Welfare helpers for X6 (efficiency within delta): optimal welfare, and the best welfare given the client's bundle.

A client-view mechanism reports only the client's bundle, so its welfare loss is bounded below by
    loss_lb = W* - max { welfare(a) : a gives the client exactly that bundle },
which is exact whenever the mechanism allocates the remaining goods optimally among the others (VCG-like designs do).
"""
from __future__ import annotations

from functools import lru_cache

N_GOODS = 5
FULL = (1 << N_GOODS) - 1


def _best_split(others: tuple[tuple[int, ...], ...], goods: int) -> int:
    """Max total value the given bidders get from the goods in mask `goods` (each good to at most one bidder)."""
    @lru_cache(maxsize=None)
    def go(i: int, left: int) -> int:
        if i == len(others):
            return 0
        best, sub = 0, left
        while True:  # every subset of `left` for bidder i
            best = max(best, others[i][sub] + go(i + 1, left & ~sub))
            if sub == 0:
                break
            sub = (sub - 1) & left
        return best
    return go(0, goods)


def mask(bundle: list[int]) -> int:
    return sum(1 << g for g in bundle)


def optimal(b: list[list[int]]) -> int:
    return _best_split(tuple(map(tuple, b)), FULL)


def best_with_client(b: list[list[int]], client_mask: int) -> int:
    return b[0][client_mask] + _best_split(tuple(map(tuple, b[1:])), FULL & ~client_mask)


def loss_lb(b: list[list[int]], bundle: list[int]) -> int:
    return optimal(b) - best_with_client(b, mask(bundle))
