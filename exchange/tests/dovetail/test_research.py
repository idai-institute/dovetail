"""Concrete finite counterexamples are distinct from complete consensus proofs."""
from pxc.dovetail.research import compare, explore


def test_small_quorums_return_a_replayable_byzantine_counterexample():
    result = explore({"nodes": 4, "faulty": 1, "quorum": 2})
    assert result["status"] == "counterexample"
    example = result["counterexample"]
    faulty = set(example["faulty"])
    assert len(faulty) <= 1
    left, right = example["left_certificate"], example["right_certificate"]
    assert left["value"] != right["value"]
    assert len(left["signers"]) == len(right["signers"]) == 2
    assert set(left["signers"]) & set(right["signers"]) <= faulty
    assert all(len(step["signs"]) <= 1 or step["node"] in faulty for step in example["trace"])


def test_larger_quorums_exhaust_pairs_and_comparison_preserves_boundaries():
    baseline = explore({"nodes": 4, "faulty": 1, "quorum": 2})
    improved = explore({"nodes": 4, "faulty": 1, "quorum": 3})
    assert improved["status"] == "exhausted" and improved["minimum_intersection"] == 2
    assert improved["safety_margin"] == 1
    result = compare(baseline, improved)
    assert result["changes"]["status"] == {"before": "counterexample", "after": "exhausted"}
    assert "liveness" in result["boundary"]


def test_budget_exhaustion_is_not_reported_as_success():
    result = explore({"nodes": 7, "faulty": 1, "quorum": 5, "max_states": 10})
    assert result["status"] == "incomplete" and result["pairs_checked"] == 10
