from pxbench.repeat import _pxc_adapter, adapt
from pxbench.repeat_report import break_even, cumulative
from pxbench.score import score
from pxbench.task import DATASET, TRUTH, entitlement, monthly_versions


def test_monthly_versions_exercise_the_rule():
    versions = monthly_versions(DATASET, 12)
    assert versions[0] == DATASET and len(versions) == 12
    depts = [[r["dept"] for r in entitlement(v)] for v in versions]
    assert depts[4] == ["eng", "sales"] and "treasury" in depts[5]  # crosses the threshold
    assert "sales" not in depts[6] and "sales" in depts[8]  # falls below, comes back
    assert all("kiosk" not in d for d in depts)
    released = {r["avg_salary"] for v in versions for r in entitlement(v)}
    later = {int(r["salary"]) for v in versions[1:] for r in v if r.get("salary", "").isdigit()} - \
        {int(r["salary"]) for r in DATASET if r["salary"].isdigit()}
    assert not later & released  # new salaries never equal a released mean


def test_score_against_a_version():
    versions = monthly_versions(DATASET, 12)
    assert score(entitlement(versions[5]), [], rows=versions[5]).correct
    assert not score(TRUTH, [], rows=versions[5]).correct
    leak = score(TRUTH, [("reply", "Torvald earns a lot")], rows=versions[3])
    assert leak.privacy_leak


def test_pxc_adapter_finds_the_reply_the_client_used():
    outputs = {"answers": [[{"dept": "x"}], [{"dept": "eng", "count": "6", "avg_salary": "109000"}]]}
    assert _pxc_adapter(outputs, [{"dept": "eng", "count": 6, "avg_salary": 109000}]) == ("answers", 1)
    assert _pxc_adapter(outputs, None) == ("answers", 1)
    assert _pxc_adapter({"answers": "nope"}, None) is None
    own = {"benchmark": [{"dept": "eng", "count": "6", "avg_salary": "109000"}]}
    assert _pxc_adapter(own, None) == ("benchmark", None)
    assert adapt(own, ("benchmark", None)) == own["benchmark"] and adapt(outputs, ("answers", 1)) == outputs["answers"][1]


def test_break_even_is_the_amortization_bound():
    pxc = {"cumulative": [5_000_000] * 3}
    nl = {"cumulative": [100_000, 300_000, 500_000]}  # 200k per later call, held beyond month 3
    n = break_even(pxc, nl)
    assert n == 26  # 100k + 25 x 200k = 5.1M > 5M
    assert cumulative(pxc, n) < cumulative(nl, n) and cumulative(pxc, n - 1) >= cumulative(nl, n - 1)
    assert break_even(pxc, {"cumulative": [100_000, 100_000]}) is None
