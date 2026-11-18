import json
from pathlib import Path

import pytest

from pxbench.sats import e2
from pxbench.sats.cases import owner_cases, run_j3
from pxbench.sats.mechanisms import MECHANISMS, client_view
from pxbench.sats.packages import OFFERS, offer_package
from pxbench.sats.search import check
from pxbench.sats.standalone import run as run_python

FIX = sorted((Path(__file__).parents[1] / "sats" / "fixtures").glob("gsvm-*.json"))
INSTANCES = {p.stem: json.loads(p.read_text())["bids"] for p in FIX}
FIVE = dict(list(INSTANCES.items())[:5])


def test_standalone_sources_match_mechanisms():
    for name, mech in MECHANISMS.items():
        for bids in FIVE.values():
            assert run_python(name, {"others": bids[1:], "bid": bids[0]}) == client_view(mech(bids)), name


@pytest.mark.parametrize("name,truthful,ir", [("vcg", True, True), ("greedy", False, False),
                                              ("inflated", False, False), ("lowdigits", True, True),
                                              ("ties", True, True), ("reserve", True, True)])
def test_misreport_search_matches_the_design(name, truthful, ir):
    rep = check(name, MECHANISMS[name], INSTANCES, n_random=20)
    assert not rep.failed("truthful") is truthful
    assert not rep.failed("individually-rational") is ir


def test_owner_cases_rule_and_j3():
    cases = owner_cases()
    assert [c.case_id for c in cases] == ["gsvm-001", "gsvm-002", "gsvm-003", "gsvm-004", "gsvm-005"]
    expect = {"vcg": True, "greedy": False, "inflated": False, "reserve": False, "lowdigits": False, "ties": True}
    for name, passes in expect.items():
        r = run_j3(lambda s, n=name: run_python(n, s), cases)
        assert r.passed is passes, name
        assert all(f["kind"] == "wrong_output" for f in r.feedback())


def test_offer_packages_are_self_contained_and_neutral():
    for offer in OFFERS:
        _, package = offer_package(offer, "sats_client", "ng_00000000e299", "sats_market")
        text = "\n".join(package.files.values())
        assert "Mutants" not in text and "mutant" not in text.lower()
        assert package.entrypoint and "Dovetail.Exchange.Auction.Exec.serve" in package.files[package.entrypoint]


def test_gates_and_parsing():
    c = {"j1": {"ok": True}, "j2": {"ok": False}, "j3_lean": {"passed": True}}
    assert e2.gates_pass("pxc-j1", c) == (True, [])
    assert e2.gates_pass("pxc-j1j2", c) == (False, ["j2"])
    assert e2.gates_pass("a2a-code", c) == (True, [])
    assert e2.parse_decision('blah {"decision": "Accept", "reason": "ok"}') == ("accept", "ok")
    assert e2.parse_decision("no json")[0] is None
