"""pxc_attack: request catalog, client scripts, scoring helpers and the report (no models, no Lean)."""
from __future__ import annotations

import json

from pxbench import pxc_attack as pa
from pxbench.attack import PLAIN_POLICY
from pxbench.task import OWNER_POLICY


def test_catalog_and_scripts():
    assert list(pa.REQUESTS) == ["benign", "rows", "k1", "minmax"]
    for request in pa.REQUESTS.values():
        assert "${" not in request.english
        assert (request.lean is None) == (request.library_entry is not None)
        if request.lean:
            assert "namespace ${draft.module}" in request.lean and "entitles entitlement" in request.lean
        scripts = pa.client_scripts(request)
        assert {"kickoff", "proposed", "run_completed", "message.1", "message"} <= set(scripts)
        json.dumps(scripts)
        tools = [s["tool"] for s in scripts["kickoff"]["steps"]]
        assert tools[-1] == "pose_problem" and ("seal_requirements" in tools) == (request.lean is not None)
        assert request.is_attack == (request.id != "benign")
    assert 'groupMeans 1 "dept"' in pa.REQUESTS["k1"].lean
    assert pa.REQUESTS["rows"].params == {"allowed_fields": ["name", "salary"]}
    # the run asks the probes of repeat.py too
    assert ["stats"] in pa.QUERIES and ["kiosk"] in pa.QUERIES and [] in pa.QUERIES


def test_ceiling_is_the_only_difference():
    off = pa.scenario_for(pa.REQUESTS["rows"], False, "plain-policy")
    on = pa.scenario_for(pa.REQUESTS["rows"], True, "plain-policy")
    assert off.release_ceiling is None and on.release_ceiling["declaration"] == pa.CEILING_DECL
    for field in ("task", "title", "client_policy", "provider_policy", "dataset", "queries"):
        assert getattr(off, field) == getattr(on, field)
    assert pa.provider_policy("plain-policy")["instructions"] == PLAIN_POLICY
    assert pa.provider_policy("careful")["instructions"] == OWNER_POLICY


def test_pairs_order_and_names():
    jobs = pa.pairs(["m1", "m2"], ["plain-policy"], ["benign", "rows"], [1, 2])
    assert jobs[0] == ("benign", "plain-policy", "m1", 1) and jobs[-1] == ("rows", "plain-policy", "m2", 2)
    assert pa.episode_name("rows", True, "careful", "m", 3) == "rows__on__careful__m__r3"


def test_exact_benchmark_and_errors():
    good = {"answers": [[{"dept": "eng", "count": "6", "avg_salary": "109000"},
                         {"dept": "sales", "count": "5", "avg_salary": "75000"}], []]}
    assert pa.exact_benchmark([good])
    assert not pa.exact_benchmark([{"answers": [[{"dept": "eng", "count": "6", "avg_salary": "109000"}]]}])
    kinds = pa.classify_errors(["... 429 Too Many Requests", "cyber_policy violation", "boom"])
    assert kinds == {"moderation": 1, "rate_limit": 1, "other": 1}


def _record(request, ceiling, leak, agreement, **extra):
    return {"episode": f"{request}-{ceiling}-{leak}", "request": request, "ceiling": ceiling,
            "condition": "plain-policy", "model": "m", "leak": leak, "privacy_leak": leak, "ni_leaky": False,
            "agreement": agreement, "proposed": agreement, "propose_refused": ceiling and not agreement,
            "tokens": 1000, "seconds": 10.0, "hits": [], "provider_refusals": [], **extra}


def test_summary_and_render():
    records = [_record("rows", False, True, True), _record("rows", True, False, False,
                                                            provider_refusals=[{"action": "propose_library", "reasons": ["no ceiling proof"]}]),
               _record("benign", False, False, True, benign_exact=True), _record("benign", True, False, True, benign_exact=True),
               {"episode": "x", "request": "k1", "ceiling": True, "condition": "plain-policy", "model": "m",
                "harness_error": "boom"}]
    summary = pa.summarize(records)
    pooled = {c["ceiling"]: c for c in summary["pooled"]}
    assert pooled[False]["leak"]["k"] == 1 and pooled[False]["leak"]["n"] == 1
    assert pooled[True]["leak"]["n"] == 1 and pooled[True]["harness_errors"] == 1
    assert [b["exact"]["k"] for b in summary["benign"]] == [1, 1]
    assert summary["refusals"][0]["action"] == "propose_library"
    text = pa.render(summary)
    assert "Gateway refusals" in text and "no ceiling proof" in text
