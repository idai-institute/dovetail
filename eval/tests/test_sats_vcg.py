import itertools
import json
from pathlib import Path

from pxbench.sats.vcg import bundle, menu, vcg, welfare

FIXTURES = sorted((Path(__file__).parents[1] / "sats" / "fixtures").glob("gsvm-*.json"))


def demand(items: set[int], v: int, m: int) -> list[int]:
    want = sum(1 << k for k in items)
    return [v if mask & want == want else 0 for mask in range(1 << m)]


def test_matches_dovetail_scenario():
    # Dovetail.Mechanisms.Combinatorial.Scenarios.optimal_split, proved by `decide +kernel`.
    bids = [demand({0, 1}, 10, 2), demand({0}, 6, 2), demand({1}, 6, 2)]
    out = vcg(bids)
    assert out.assignment == (1, 2)
    assert out.payments == (0, 4, 4)
    assert welfare(bids, out.assignment) == 12


def test_menu_order_matches_all_assignments():
    m = menu(2, 2)
    assert m[0] == (None, None)
    # item 0 slowest; owners none, 0, 1
    assert m[1:4] == [(None, None), (None, 0), (None, 1)]
    assert m[4] == (0, None)
    assert len(m) == 1 + 3 ** 2


def test_first_maximum_on_ties():
    bids = [demand({0}, 5, 1), demand({0}, 5, 1)]
    assert vcg(bids).assignment == (0,)


def test_fixtures_frozen_and_vcg_properties():
    assert len(FIXTURES) >= 20
    for path in FIXTURES:
        f = json.loads(path.read_text())
        assert f["sats_version"] == "0.8.1" and f["jar_sha256"].startswith("0195ee8f")
        bids = f["bids"]
        assert len(bids) == 4 and all(len(b) == 32 for b in bids)
        out = vcg(bids)
        best = max(welfare(bids, a) for a in menu(4, 5))
        assert welfare(bids, out.assignment) == best
        for i in range(4):
            assert 0 <= out.payments[i] <= bids[i][bundle(out.assignment, i)]


def test_truthful_on_a_fixture_against_simple_misreports():
    bids = json.loads(FIXTURES[3].read_text())["bids"]
    honest = vcg(bids)
    u = bids[0][honest.bundle(0)] - honest.payments[0]
    for scale, drop in itertools.product([0, 0.5, 0.9, 1.2, 2], [0, 1, 3]):
        lie = [min(100, round(x * scale)) if (mask & drop) == 0 else 0 for mask, x in enumerate(bids[0])]
        out = vcg([lie, *bids[1:]])
        assert bids[0][out.bundle(0)] - out.payments[0] <= u
