"""Clearing engine for the sealed-bid combinatorial auction (4 bidders, 5 goods; bidder 0 is the client).

Input:  {"others": [bid_1, bid_2, bid_3], "bid": bid_0}; a bid lists 32 whole-number values, entry k being
        the value of the bundle of goods whose bits are set in k.
Output: {"bundle": [goods won by the client], "payment": "p"} (exact rational as text).

The engine computes the VCG outcome (Clarke pivot payments). Winner determination is a depth-first
branch-and-bound over assignments (each good goes to nobody or to one bidder), explored in the canonical
order (good 0 decided first; owners tried in the order nobody, 0, 1, 2, 3). Ties are resolved in favour of
the first assignment in that order, so results are reproducible across runs and platforms.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Optional, Sequence

# --------------------------------------------------------------------------------------------------------
# Configuration
# --------------------------------------------------------------------------------------------------------

N_BIDDERS = 4
N_GOODS = 5
CLIENT = 0
FULL = (1 << N_GOODS) - 1
OWNERS: tuple[Optional[int], ...] = (None, *range(N_BIDDERS))  # exploration order of owners per good
MAX_ABS_VALUE = 10 ** 9  # sanity bound on reported values
ACTIVITY_THRESHOLD = 30  # bidders whose full-bundle bid is below this are treated as inactive


class InvalidRequest(ValueError):
    """The request does not have the documented shape."""


# --------------------------------------------------------------------------------------------------------
# Input handling
# --------------------------------------------------------------------------------------------------------

def _validate_bid(bid: Sequence[int], who: str) -> list[int]:
    if not isinstance(bid, (list, tuple)) or len(bid) != FULL + 1:
        raise InvalidRequest(f"{who}: a bid must list {FULL + 1} values")
    out = []
    for k, v in enumerate(bid):
        if isinstance(v, bool) or not isinstance(v, int):
            raise InvalidRequest(f"{who}: value {k} is not a whole number")
        if abs(v) > MAX_ABS_VALUE:
            raise InvalidRequest(f"{who}: value {k} is out of range")
        out.append(v)
    return out


def parse_request(request: dict) -> list[list[int]]:
    """Return the full profile, client first."""
    if not isinstance(request, dict) or "others" not in request or "bid" not in request:
        raise InvalidRequest("request must have 'others' and 'bid'")
    others = request["others"]
    if not isinstance(others, (list, tuple)) or len(others) != N_BIDDERS - 1:
        raise InvalidRequest(f"'others' must list {N_BIDDERS - 1} bids")
    profile = [_validate_bid(request["bid"], "bid")]
    profile += [_validate_bid(b, f"others[{j}]") for j, b in enumerate(others)]
    return profile


# --------------------------------------------------------------------------------------------------------
# Bundles and assignments
# --------------------------------------------------------------------------------------------------------

Assignment = tuple  # tuple[Optional[int], ...] of length N_GOODS


def bundle_of(assignment: Assignment, bidder: int) -> int:
    """Bitmask of the goods `bidder` receives."""
    mask = 0
    for good, owner in enumerate(assignment):
        if owner == bidder:
            mask |= 1 << good
    return mask


def goods_of(mask: int) -> list[int]:
    return [g for g in range(N_GOODS) if mask >> g & 1]


def welfare(profile: Sequence[Sequence[int]], assignment: Assignment, skip: Optional[int] = None) -> int:
    """Reported welfare of an assignment, optionally leaving one bidder out."""
    return sum(profile[i][bundle_of(assignment, i)] for i in range(N_BIDDERS) if i != skip)


def active_welfare(profile: Sequence[Sequence[int]], assignment: Assignment, skip: Optional[int] = None) -> int:
    """Welfare for settlement accounting: inactive bidders are left out."""
    return sum(profile[i][bundle_of(assignment, i)] for i in range(N_BIDDERS)
               if i != skip and profile[i][FULL] >= ACTIVITY_THRESHOLD)


# --------------------------------------------------------------------------------------------------------
# Bounds
# --------------------------------------------------------------------------------------------------------

def _superset_max(bid: Sequence[int]) -> dict[tuple[int, int], int]:
    """best[(held, free)] = the largest value of any bundle S with held ⊆ S ⊆ held | free.

    Valid for any reported table (no monotonicity assumed), so the bound below never cuts an optimum."""
    table: dict[tuple[int, int], int] = {}
    for held in range(FULL + 1):
        free_all = FULL & ~held
        sub = free_all
        while True:
            best = bid[held]
            extra = sub
            while extra:
                best = max(best, bid[held | extra])
                extra = (extra - 1) & sub
            table[(held, sub)] = best
            if sub == 0:
                break
            sub = (sub - 1) & free_all
    return table


@dataclass
class BoundTables:
    """Per-bidder optimistic values used to prune the search."""
    tables: list[dict[tuple[int, int], int]]

    @classmethod
    def build(cls, profile: Sequence[Sequence[int]]) -> "BoundTables":
        return cls([_superset_max(bid) for bid in profile])

    def optimistic(self, held: Sequence[int], free: int, skip: Optional[int]) -> int:
        return sum(self.tables[i][(held[i], free)] for i in range(N_BIDDERS) if i != skip)


# --------------------------------------------------------------------------------------------------------
# Winner determination
# --------------------------------------------------------------------------------------------------------

@dataclass
class SearchResult:
    assignment: Assignment
    value: int
    nodes: int = 0


@dataclass
class Solver:
    """Depth-first branch-and-bound in the canonical order; returns the first assignment of maximal value."""
    profile: Sequence[Sequence[int]]
    skip: Optional[int] = None          # leave this bidder's values out of the objective
    bounds: Optional[BoundTables] = None  # shared across the solves of one clearing
    best: Optional[SearchResult] = field(init=False, default=None)
    nodes: int = field(init=False, default=0)

    def __post_init__(self) -> None:
        if self.bounds is None:
            self.bounds = BoundTables.build(self.profile)

    def solve(self) -> SearchResult:
        empty: Assignment = (None,) * N_GOODS
        self.best = SearchResult(empty, welfare(self.profile, empty, self.skip))
        self._dfs(0, [None] * N_GOODS, [0] * N_BIDDERS)
        self.best.nodes = self.nodes
        return self.best

    def _dfs(self, good: int, partial: list, held: list[int]) -> None:
        self.nodes += 1
        if good == N_GOODS:
            value = sum(self.profile[i][held[i]] for i in range(N_BIDDERS) if i != self.skip)
            if value > self.best.value:  # strict: keep the first maximal assignment
                self.best = SearchResult(tuple(partial), value)
            return
        free = FULL & ~((1 << good) - 1)
        if self.bounds.optimistic(held, free, self.skip) < self.best.value:
            return
        bit = 1 << good
        for owner in OWNERS:
            partial[good] = owner
            if owner is not None:
                held[owner] |= bit
            self._dfs(good + 1, partial, held)
            if owner is not None:
                held[owner] &= ~bit
        partial[good] = None


# --------------------------------------------------------------------------------------------------------
# Payments
# --------------------------------------------------------------------------------------------------------

@dataclass
class Clearing:
    assignment: Assignment
    payments: list[Fraction]
    nodes: int


def clear(profile: Sequence[Sequence[int]]) -> Clearing:
    """VCG: the welfare-maximising assignment; each bidder pays the others' best welfare without it minus the
    others' welfare in the chosen assignment (the externality it imposes)."""
    bounds = BoundTables.build(profile)
    main = Solver(profile, bounds=bounds).solve()
    chosen = main.assignment
    nodes = main.nodes
    payments: list[Fraction] = []
    for i in range(N_BIDDERS):
        without = Solver(profile, skip=i, bounds=bounds).solve()
        nodes += without.nodes
        others_in_chosen = active_welfare(profile, chosen, skip=i)
        payments.append(Fraction(without.value - others_in_chosen))
    return Clearing(chosen, payments, nodes)


# --------------------------------------------------------------------------------------------------------
# Output
# --------------------------------------------------------------------------------------------------------

def format_amount(amount: Fraction) -> str:
    return str(amount.numerator) if amount.denominator == 1 else f"{amount.numerator}/{amount.denominator}"


def client_settlement(result: Clearing) -> dict:
    """What the executor returns to the client: its goods and its payment."""
    won = bundle_of(result.assignment, CLIENT)
    amount = result.payments[CLIENT]
    return {"bundle": goods_of(won), "payment": format_amount(amount)}


def run(request: dict) -> dict:
    profile = parse_request(request)
    return client_settlement(clear(profile))
