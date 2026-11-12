"""Deterministic gates: pure functions over the human-authored `Policy`, locally stored receipts and
facts read from the exchange. No I/O, no clock, no LLM.

Every gate returns a `Decision`. The server turns a denial into a `ToolError` that lists each failed
condition, and writes every decision (allowed or not) to the audit log.
"""
from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from datetime import datetime

from ..core.config import ExchangeEndpoint
from ..core.models import AgentCard, CheckReceipt, DeclineCode, ExecutorRef, Policy, Review
from ..core.release_ceiling import PROOF_NAME, ceiling_digest, proof_name, side_module


@dataclass(frozen=True)
class Decision:
    allowed: bool
    reasons: tuple[str, ...] = ()
    code: str | None = None  # a DeclineCode the caller should use, when one applies
    evidence: CheckReceipt | None = None  # the receipt that satisfied the gate, if any

    def __bool__(self) -> bool:
        return self.allowed

    def explain(self, action: str) -> str:
        if self.allowed:
            return f"{action}: allowed"
        lines = "\n".join(f"- {reason}" for reason in self.reasons)
        return f"{action} refused by the party gateway (policy of the human owner):\n{lines}"


def family_of(entry_id: str | None) -> str | None:
    """`data-access/projection` -> `data-access`."""
    return entry_id.split("/", 1)[0] if entry_id else None


def family_allowed(policy: Policy, family: str | None) -> bool:
    """`allowed_families=None` allows everything. A spec with no library family cannot be classified
    deterministically, so it passes this gate and is left to the negotiator's judgement."""
    return policy.allowed_families is None or family is None or family in policy.allowed_families


def client_allowed(policy: Policy, client: str) -> Decision:
    """Provider side: banned clients and clients outside `trusted_clients` (when set) are refused."""
    if client in policy.banned_clients:
        return Decision(False, (f"client {client!r} is in policy.banned_clients",),
                        code=DeclineCode.UNTRUSTED_CLIENT)
    if policy.trusted_clients is not None and client not in policy.trusted_clients:
        return Decision(False, (f"client {client!r} is not in policy.trusted_clients",),
                        code=DeclineCode.UNTRUSTED_CLIENT)
    return Decision(True)


def passing_receipt(policy: Policy, receipts: Iterable[CheckReceipt], package_sha256: str,
                    spec_source_sha256: str) -> CheckReceipt | None:
    """A receipt bound to exactly these digests that proves the package meets the spec.

    A library-trust receipt counts only while its library is still trusted; it is preferred because
    it marks the package as a library package (relevant for `require_human_review=non_library`).
    """
    library = check = None
    for receipt in receipts:
        if (receipt.package_sha256, receipt.spec_source_sha256) != (package_sha256, spec_source_sha256):
            continue
        if not (receipt.ok and receipt.request_satisfied):
            continue
        if receipt.kind == "library-trust" and receipt.report.get("library_id") in policy.trusted_libraries:
            library = library or receipt
        elif receipt.kind == "check-request" and receipt.spec_seal_sha256:
            check = check or receipt
    return library or check


def review_required(policy: Policy, library: bool) -> bool:
    mode = policy.require_human_review
    return mode == "always" or (mode == "non_library" and not library)


def latest_review(reviews: Sequence[Review], party: str, since: datetime | None) -> Review | None:
    """The party's most recent review requested at or after `since` (the latest proposal time)."""
    mine = [r for r in reviews if r.requested_by == party and (since is None or r.requested_at >= since)]
    return max(mine, key=lambda r: r.requested_at, default=None)


def _executor_reasons(policy: Policy, executor: ExecutorRef | None,
                      known: Sequence[ExecutorRef] = ()) -> list[str]:
    """Trusted by id, and, when the party has the executor configured, at exactly that URL (a trusted
    id at someone else's URL would receive the party's private inputs)."""
    if executor is None:
        return ["the proposal names no executor; an agreement needs an executor listed in "
                "policy.trusted_executors"]
    if executor.executor_id not in policy.trusted_executors:
        return [f"executor {executor.executor_id!r} is not in policy.trusted_executors "
                f"{policy.trusted_executors}"]
    configured = {ref.executor_id: ref.url for ref in known}
    if executor.executor_id in configured and configured[executor.executor_id] != executor.url:
        return [f"executor {executor.executor_id!r} is named at {executor.url}, but your configuration "
                f"has it at {configured[executor.executor_id]}"]
    return []


def can_accept(policy: Policy, *, package_sha256: str, spec_source_sha256: str,
               receipts: Iterable[CheckReceipt], executor: ExecutorRef | None,
               reviews: Sequence[Review], proposal_at: datetime | None,
               assumptions: Sequence[str] = (), known_executors: Sequence[ExecutorRef] = ()) -> Decision:
    """Client accept gate. All must hold:
    1. a passing receipt for exactly (package_sha256, spec_source_sha256): check-request with
       `request_satisfied` against the party's own seal, or library-trust for a trusted library;
    2. the executor is in `policy.trusted_executors` (at its configured URL, if configured);
    3. no manifest assumption is in `policy.banned_assumptions`;
    4. if `require_human_review` applies, the party's latest review requested for this round
       (at or after the proposal) is approved.
    """
    reasons: list[str] = []
    evidence = passing_receipt(policy, receipts, package_sha256, spec_source_sha256)
    if evidence is None:
        reasons.append(f"no passing receipt for package {package_sha256[:16]}... against your own sealed "
                       f"spec {spec_source_sha256[:16]}...: call verify_proposal first; if it already "
                       "failed, the package does not meet your spec (counter or decline)")
    reasons += _executor_reasons(policy, executor, known_executors)
    banned = sorted(set(assumptions) & set(policy.banned_assumptions))
    if banned:
        reasons.append(f"the package manifest relies on banned assumptions {banned}")
    library = evidence is not None and evidence.kind == "library-trust"
    if review_required(policy, library):
        review = latest_review(reviews, policy.agent_id, proposal_at)
        mode = policy.require_human_review
        if review is None:
            reasons.append(f"policy requires human review (require_human_review={mode}) for this round: "
                           "call request_human_review, then wait for the human's decision")
        elif review.status == "pending":
            reasons.append(f"human review {review.review_id} is still pending: wait_for_update until "
                           "the human decides")
        elif review.status == "rejected":
            reasons.append(f"the human rejected review {review.review_id}"
                           f"{': ' + review.note if review.note else ''}; counter or decline instead")
    return Decision(not reasons, tuple(reasons), evidence=evidence)


def ceiling_receipt(policy: Policy, receipts: Iterable[CheckReceipt], package_sha256: str) -> CheckReceipt | None:
    """A passing release-ceiling receipt for exactly this package and the owner's current ceiling."""
    if policy.release_ceiling is None:
        return None
    bound = (package_sha256, ceiling_digest(policy.release_ceiling))
    return next((r for r in receipts if r.kind == "release-ceiling" and r.ok and r.request_satisfied
                 and (r.package_sha256, r.spec_source_sha256) == bound), None)


def ceiling_reason(policy: Policy, package_sha256: str, candidate_module: str | None) -> str:
    ceiling = policy.release_ceiling
    assert ceiling is not None
    name = proof_name(candidate_module) if candidate_module else f"<candidate>.{PROOF_NAME}"
    return (f"no passing release-ceiling check for package {package_sha256[:16]}...: your owner's ceiling is "
            f"\"{ceiling.english}\" (Lean `{ceiling.declaration}`), and propose needs a Lean proof `{name} : "
            f"Dovetail.Exchange.DataAccess.RespectsCeiling ({ceiling.declaration}) code` (in the candidate module, or "
            f"in the side module `{side_module(candidate_module) if candidate_module else '<candidate>Ceiling'}` for a "
            "library reference), checked by self_check. Prove it, typically by `onlyLearns_of_within only_learns h` "
            "with `h : Within <client entitlement> <ceiling>`. If the client's entitlement reveals more than the "
            f"ceiling, it cannot be proved: decline with code {DeclineCode.EXCEEDS_CEILING.value}, or ask the client "
            "(send_message) to restate its spec within the ceiling published on your card")


def can_propose(policy: Policy, *, client: str, family: str | None, package_sha256: str,
                spec_source_sha256: str, self_checks: Iterable[CheckReceipt],
                library_sha256: str | None, executor: ExecutorRef | None,
                known_executors: Sequence[ExecutorRef] = (), ceiling_checks: Iterable[CheckReceipt] = (),
                candidate_module: str | None = None) -> Decision:
    """Provider propose gate. All must hold:
    1. the client is allowed (`client_allowed`) and the spec family is allowed;
    2. a passing self-check receipt for exactly (package_sha256, spec_source_sha256), or the package
       is a library reference whose locally recomputed trusted digest equals package_sha256;
    3. the executor is in `policy.trusted_executors`;
    4. when `policy.release_ceiling` is set: a passing release-ceiling receipt for exactly
       (package_sha256, digest(ceiling)), library references included.
    """
    who = client_allowed(policy, client)
    reasons = list(who.reasons)
    if not family_allowed(policy, family):
        reasons.append(f"family {family!r} is not in policy.allowed_families {policy.allowed_families}")
    evidence = next((r for r in self_checks
                     if r.kind == "check-request" and r.ok and r.request_satisfied and r.spec_seal_sha256
                     and (r.package_sha256, r.spec_source_sha256) == (package_sha256, spec_source_sha256)),
                    None)
    if evidence is None and not (library_sha256 and library_sha256 == package_sha256):
        reasons.append(f"no passing self_check for package {package_sha256[:16]}... against the current "
                       f"spec {spec_source_sha256[:16]}...: run self_check (or propose_library for a "
                       "library reference)")
    reasons += _executor_reasons(policy, executor, known_executors)
    if policy.release_ceiling is not None and ceiling_receipt(policy, ceiling_checks, package_sha256) is None:
        reasons.append(ceiling_reason(policy, package_sha256, candidate_module))
    return Decision(not reasons, tuple(reasons), code=who.code, evidence=evidence)


def can_decline(policy: Policy, *, role: str, client: str, code: str) -> Decision:
    """Decline codes must be valid, and a provider may not claim `untrusted_client` for a client its
    policy trusts, or `exceeds_ceiling` without a release ceiling (the code is a statement about policy,
    so it must be true)."""
    if code not in set(DeclineCode):
        return Decision(False, (f"unknown decline code {code!r}; use one of {[c.value for c in DeclineCode]}",))
    if role == "provider" and code == DeclineCode.UNTRUSTED_CLIENT and client_allowed(policy, client):
        return Decision(False, (f"policy trusts client {client!r}; untrusted_client would misreport your "
                                "policy (use cannot_provide, out_of_scope or other)",))
    if code == DeclineCode.EXCEEDS_CEILING and (role != "provider" or policy.release_ceiling is None):
        return Decision(False, ("exceeds_ceiling is for a provider whose policy sets a release_ceiling; yours "
                                "does not (use cannot_provide, out_of_scope or other)",))
    return Decision(True)


def choose_exchange(card: AgentCard, policy: Policy,
                    configured: Sequence[ExchangeEndpoint]) -> ExchangeEndpoint | None:
    """An exchange both sides can use: listed on the provider's card and configured locally (we
    connect to OUR configured URL, never the card's). Ordered by `policy.preferred_exchanges`, then
    configuration order."""
    accepted = {ref.exchange_id for ref in card.exchanges}
    rank = {exchange_id: i for i, exchange_id in enumerate(policy.preferred_exchanges)}
    candidates = sorted((e for e in configured if e.exchange_id in accepted),
                        key=lambda e: rank.get(e.exchange_id, len(rank)))
    return candidates[0] if candidates else None
