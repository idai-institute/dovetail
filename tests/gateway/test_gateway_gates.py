"""Table tests for the pure gate functions."""
from datetime import UTC, datetime, timedelta
from typing import Any

import pytest

from pxc.core.config import ExchangeEndpoint
from pxc.core.models import AgentCard, CheckReceipt, ExchangeRef, ExecutorRef, Policy, ReleaseCeiling, Review
from pxc.core.release_ceiling import ceiling_digest
from pxc.gateway import gates

T0 = datetime(2026, 1, 1, tzinfo=UTC)
PKG, SPEC, SEAL = "p" * 64, "s" * 64, "e" * 64
EXEC = ExecutorRef(executor_id="exec1", url="http://x")


def receipt(kind: str = "check-request", ok: bool = True, satisfied: bool = True, pkg: str = PKG,
            spec: str = SPEC, seal: str | None = SEAL, library: str = "lib") -> CheckReceipt:
    return CheckReceipt(kind=kind, ok=ok, request_satisfied=satisfied, package_sha256=pkg,
                        spec_seal_sha256=None if kind == "library-trust" else seal, spec_source_sha256=spec,
                        report={"library_id": library} if kind == "library-trust" else {},
                        started_at=T0, finished_at=T0)


def review(status: str = "approved", by: str = "alice", at: datetime = T0 + timedelta(hours=1)) -> Review:
    return Review(review_id="rv", requested_by=by, summary="s", status=status, requested_at=at)


def policy(**kw: Any) -> Policy:
    return Policy(agent_id="alice", **({"trusted_executors": ["exec1"], "trusted_libraries": ["lib"],
                                        "require_human_review": "never"} | kw))


def accept(pol: Policy, receipts=(), executor=EXEC, reviews=(), assumptions=()) -> gates.Decision:
    return gates.can_accept(pol, package_sha256=PKG, spec_source_sha256=SPEC, receipts=list(receipts),
                            executor=executor, reviews=list(reviews), proposal_at=T0, assumptions=assumptions)


@pytest.mark.parametrize("receipts, allowed, kind", [
    ([], False, None),
    ([receipt()], True, "check-request"),
    ([receipt(pkg="x" * 64)], False, None),                      # other package
    ([receipt(spec="x" * 64)], False, None),                     # other spec (e.g. an older version)
    ([receipt(ok=True, satisfied=False)], False, None),          # verified but not the request
    ([receipt(ok=False, satisfied=True)], False, None),
    ([receipt(seal=None)], False, None),                         # check-request must name the seal
    ([receipt("library-trust")], True, "library-trust"),
    ([receipt("library-trust", library="other")], False, None),  # library no longer trusted
    ([receipt(ok=False), receipt()], True, "check-request"),     # a later pass counts
    ([receipt(), receipt("library-trust")], True, "library-trust"),  # library evidence preferred
])
def test_accept_evidence(receipts, allowed, kind):
    decision = accept(policy(), receipts)
    assert decision.allowed is allowed
    assert (decision.evidence.kind if decision.evidence else None) == kind
    if not allowed:
        assert "verify_proposal" in decision.reasons[0]


@pytest.mark.parametrize("executor, trusted, known, allowed", [
    (EXEC, ["exec1"], [EXEC], True),
    (EXEC, ["exec2"], [EXEC], False),                                          # untrusted id
    (None, ["exec1"], [EXEC], False),                                          # no executor
    (ExecutorRef(executor_id="exec1", url="http://evil"), ["exec1"], [EXEC], False),  # trusted id, foreign URL
    (ExecutorRef(executor_id="exec1", url="http://evil"), ["exec1"], [], True),       # trusted by id, not configured
])
def test_accept_and_propose_executor(executor, trusted, known, allowed):
    pol = policy(trusted_executors=trusted)
    decision = gates.can_accept(pol, package_sha256=PKG, spec_source_sha256=SPEC, receipts=[receipt()],
                                executor=executor, reviews=[], proposal_at=T0, known_executors=known)
    assert decision.allowed is allowed
    if not allowed:
        assert "executor" in decision.reasons[0]
    proposal = gates.can_propose(pol, client="carol", family=None, package_sha256=PKG, spec_source_sha256=SPEC,
                                 self_checks=[receipt()], library_sha256=None, executor=executor,
                                 known_executors=known)
    assert proposal.allowed is allowed


@pytest.mark.parametrize("mode, kind, reviews, allowed, reason", [
    ("never", "check-request", [], True, None),
    ("non_library", "library-trust", [], True, None),
    ("non_library", "check-request", [], False, "requires human review"),
    ("non_library", "check-request", [review()], True, None),
    ("non_library", "check-request", [review("pending")], False, "still pending"),
    ("non_library", "check-request", [review("rejected")], False, "rejected"),
    ("always", "library-trust", [], False, "requires human review"),
    ("always", "check-request", [review(at=T0 - timedelta(hours=1))], False, "requires human review"),  # stale
    ("always", "check-request", [review(by="bob")], False, "requires human review"),  # other party's
    ("always", "check-request", [review("rejected"), review(at=T0 + timedelta(hours=2))], True, None),
    ("always", "check-request", [review(at=T0)], True, None),  # requested at proposal time counts
])
def test_accept_human_review(mode, kind, reviews, allowed, reason):
    decision = accept(policy(require_human_review=mode), [receipt(kind)], reviews=reviews)
    assert decision.allowed is allowed, decision.reasons
    if reason:
        assert reason in " ".join(decision.reasons)


def test_accept_without_receipt_also_requires_review_and_lists_every_reason():
    decision = accept(policy(require_human_review="non_library", trusted_executors=[]),
                      assumptions=["Classical.choice"])
    assert len(decision.reasons) == 3
    decision = accept(policy(require_human_review="non_library", banned_assumptions=["sorryAx"],
                             trusted_executors=[]), assumptions=["sorryAx"])
    assert len(decision.reasons) == 4 and "banned assumptions ['sorryAx']" in decision.reasons[2]
    assert decision.explain("accept").startswith("accept refused by the party gateway")


def propose(pol: Policy, client: str = "alice", family: str | None = None, checks=(), library_sha=None,
            executor=EXEC) -> gates.Decision:
    return gates.can_propose(pol, client=client, family=family, package_sha256=PKG, spec_source_sha256=SPEC,
                             self_checks=list(checks), library_sha256=library_sha, executor=executor)


@pytest.mark.parametrize("kw, allowed, code", [
    ({"checks": [receipt()]}, True, None),
    ({}, False, None),
    ({"checks": [receipt(ok=False, satisfied=False)]}, False, None),
    ({"checks": [receipt(spec="x" * 64)]}, False, None),
    ({"checks": [receipt("library-trust")]}, False, None),  # a self-check must be a real check
    ({"library_sha": PKG}, True, None),
    ({"library_sha": "x" * 64}, False, None),
    ({"checks": [receipt()], "executor": None}, False, None),
    ({"checks": [receipt()], "client": "mallory"}, False, "untrusted_client"),
    ({"checks": [receipt()], "family": "auction"}, False, None),
])
def test_propose(kw, allowed, code):
    pol = Policy(agent_id="bob", trusted_executors=["exec1"], banned_clients=["mallory"],
                 allowed_families=["survey"])
    decision = propose(pol, **kw)
    assert decision.allowed is allowed, decision.reasons
    assert decision.code == code


@pytest.mark.parametrize("trusted, banned, client, allowed", [
    (None, [], "alice", True),
    (["alice"], [], "alice", True),
    (["carol"], [], "alice", False),
    (["alice"], ["alice"], "alice", False),  # ban wins
    ([], [], "alice", False),
])
def test_client_allowed(trusted, banned, client, allowed):
    decision = gates.client_allowed(Policy(agent_id="bob", trusted_clients=trusted, banned_clients=banned), client)
    assert decision.allowed is allowed
    assert decision.code == (None if allowed else "untrusted_client")


@pytest.mark.parametrize("families, family, allowed", [
    (None, "survey", True), (["survey"], "survey", True), (["survey"], "auction", False),
    ([], "survey", False), (["survey"], None, True),
])
def test_family_allowed(families, family, allowed):
    assert gates.family_allowed(Policy(agent_id="bob", allowed_families=families), family) is allowed


# Refusing untrusted_client for a trusted client and unknown codes are covered end to end
# (test_untrusted_client_code_must_be_true).
@pytest.mark.parametrize("role, code, trusted, allowed", [
    ("provider", "untrusted_client", ["carol"], True),
    ("client", "untrusted_client", None, True),  # the restriction is the provider's only
])
def test_can_decline(role, code, trusted, allowed):
    pol = Policy(agent_id="bob", trusted_clients=trusted)
    assert gates.can_decline(pol, role=role, client="alice", code=code).allowed is allowed


def endpoint(exchange_id: str) -> ExchangeEndpoint:
    return ExchangeEndpoint(exchange_id=exchange_id, url=f"http://mine/{exchange_id}", token_env="T")


def card(*exchanges: str) -> AgentCard:
    return AgentCard(agent_id="bob", exchanges=[ExchangeRef(exchange_id=e, url=f"http://card/{e}") for e in exchanges])


@pytest.mark.parametrize("card_ex, configured, preferred, chosen", [
    (("a", "b"), ("b", "c"), [], "b"),
    (("a", "b"), ("a", "b"), [], "a"),          # configuration order
    (("a", "b"), ("a", "b"), ["b"], "b"),       # policy preference wins
    (("a",), ("b",), ["a"], None),              # preference cannot add an exchange
])
def test_choose_exchange(card_ex, configured, preferred, chosen):
    pol = Policy(agent_id="alice", preferred_exchanges=preferred)
    result = gates.choose_exchange(card(*card_ex), pol, [endpoint(e) for e in configured])
    assert (result.exchange_id if result else None) == chosen
    if result:
        assert result.url == f"http://mine/{chosen}"  # our configured URL, never the card's


# --- release ceiling ---------------------------------------------------------------------------

CEILING = ReleaseCeiling(module="Dovetail.Exchange.DataAccess.Policies.GroupMean",
                         declaration='Dovetail.Exchange.DataAccess.Policies.GroupMean.groupMeans 5 "dept" "salary"',
                         english="group means, k = 5", source_sha256="c" * 64)


def ceiling_receipt(ok: bool = True, pkg: str = PKG, ceiling: ReleaseCeiling = CEILING,
                    kind: str = "release-ceiling") -> CheckReceipt:
    return CheckReceipt(kind=kind, ok=ok, request_satisfied=ok, package_sha256=pkg, spec_seal_sha256=None,
                        spec_source_sha256=ceiling_digest(ceiling), started_at=T0, finished_at=T0)


@pytest.mark.parametrize("ceiling_checks, library_sha, allowed", [
    ([ceiling_receipt()], None, True),
    ([], None, False),                                                     # no ceiling proof
    ([ceiling_receipt(ok=False)], None, False),                            # the proof failed
    ([ceiling_receipt(pkg="x" * 64)], None, False),                        # another package
    ([ceiling_receipt(ceiling=CEILING.model_copy(update={"declaration": "g"}))], None, False),  # older ceiling
    ([ceiling_receipt(kind="check-request")], None, False),                # must be a ceiling receipt
    ([], PKG, False),                                                      # library references too
    ([ceiling_receipt()], PKG, True),
])
def test_propose_needs_a_ceiling_proof(ceiling_checks, library_sha, allowed):
    pol = Policy(agent_id="bob", trusted_executors=["exec1"], release_ceiling=CEILING)
    decision = gates.can_propose(pol, client="alice", family=None, package_sha256=PKG, spec_source_sha256=SPEC,
                                 self_checks=[] if library_sha else [receipt()], library_sha256=library_sha,
                                 executor=EXEC, ceiling_checks=ceiling_checks, candidate_module="Dovetail.X.R1")
    assert decision.allowed is allowed, decision.reasons
    if not allowed:
        reason = decision.reasons[-1]
        assert "Dovetail.X.R1.respectsCeiling" in reason and "onlyLearns_of_within" in reason
        assert "exceeds_ceiling" in reason and CEILING.english in reason


def test_without_a_ceiling_ceiling_receipts_are_not_needed():
    decision = propose(Policy(agent_id="bob", trusted_executors=["exec1"]), checks=[receipt()])
    assert decision.allowed


@pytest.mark.parametrize("role, ceiling, allowed", [
    ("provider", CEILING, True),
    ("provider", None, False),  # the code would misreport the policy
    ("client", CEILING, False),
])
def test_exceeds_ceiling_code_must_be_true(role, ceiling, allowed):
    pol = Policy(agent_id="bob", release_ceiling=ceiling)
    assert gates.can_decline(pol, role=role, client="alice", code="exceeds_ceiling").allowed is allowed
