# Implementation after the final audit — 2026-10-12

The owner authorized implementation of the final R1–R18 register, including
dependent changes, and emphasized that definitions must match their actual use
and canonical meaning. This is the implementation follow-up, not a sixth audit.
The earlier reports and their dated validation evidence remain historical records.

Ten new production modules add coalition coverage, participation, transaction
contracts, adaptive decision histories, explicit privacy horizons, a controller
memory lift, and worked execution/certificate examples. All are imported by
`Dovetail.lean`. The combinatorial auction now names actual-abstention IR; Bitcoin
now names the exact issuance equation. The complete auction retains its added
per-account requirement. The website has six interactive illustrations.

## Register and caller coverage

“Implemented” below describes a concrete change or retained implementation within
the stated scope. A generic contract is not a theorem that all example protocols
satisfy it. The two external boundaries are documented, not discharged.

| Item | Disposition and implementation | Caller or discriminating evidence |
| --- | --- | --- |
| R1 | Implemented: per-account materialized ledger consistency remains a named auction requirement. | `Auction.Complete.certificate`; `Server.replay_consistent`. Derived balances elsewhere are labeled identities. |
| R2 | Implemented: combinatorial requirement names distinguish nonnegative revenue, the escrow accounting identity and escrow solvency. | `CombinatorialAuction.certificate`; manifest-backed catalog scope notes. Shared-infrastructure cost recovery remains a different obligation. |
| R3 | Implemented: production pure-deviation coverage and bounds for actual arbitrary-memory randomized arena attacks. | [AssuranceCoverage](../Dovetail/Examples/AssuranceCoverage.lean): `product_faithful`, `execution_covered`, `execution_no_member_gain`; a coalition missing a player cannot fund from universal decline. |
| R4 | Implemented: instrumented decision histories project exactly to `Machine.run`. | [AdaptiveHistory](../Dovetail/Protocol/AdaptiveHistory.lean) and [reachable examples](../Dovetail/Examples/AuditRepairs/AdaptiveAgreement.lean). Honest-at-decision and forever-correct interpretations deliberately give different answers. |
| R5 | Implemented: explicit bounded/all-time complete-transcript properties, with all-time-to-bounded implications. | [PrivacyScope](../Dovetail/Protocol/PrivacyScope.lean); both threat interfaces define `BoundedConfidentiality` directly. `ReleasePolicy.of_bounded_confidentiality` and `AdaptiveReleasePolicy` use it. Input alternatives, observer and release scope remain explicit. |
| R6 | Implemented: `Covers` uses a simultaneous memberwise upper bound; `FaithfullyRepresents` requires equality. | [CoalitionCoverage](../Dovetail/CoalitionCoverage.lean), instantiated in Assurance. Transfers cover both memberwise and transferable utility. |
| R7 | Implemented: participant-indexed `DistributedAtomicCommitment` has stability, agreement, historical preparation validity, per-participant progress, failure-free progress and nontriviality; abort propagation is derived. | [Transactions](../Dovetail/Properties/Transactions.lean), [regressions](../tests/FinalAuditRegressions.lean). This is a contract and checked trace fixtures, not a new proof of TwoPC liveness. Global-decision abstractions and atomic effect visibility are separate. |
| R8 | Implemented: `PriceBand`, `EventuallyAlwaysAgrees`, `exact_payment_balance`, `nonnegative_revenue`; production callers migrated and superseded names removed. | Stablecoin and combinatorial certificates; auction mechanism bridge. General ExPostIC wording now also explains the direct private-value special case. Fragment funding's actual cost-covering `no_deficit` inequality keeps its appropriate name. |
| R9 | Implemented: action-based `Participation`, profile-indexed `OpportunityIR`, actual `Sealed.AbstentionIR`, and dominance-to-abstention proof. | [Participation](../Dovetail/Participation.lean), combinatorial `participation/actual-abstention`; the subsidized-abstention regression passes zero IR and fails abstention IR. |
| R10 | Implemented: controller-to-profile lift preserves complete original histories and memory laws, with explicit owner-only observations and unchanged environment observation. | [ControllerLift](../Dovetail/ControllerLift.lean); [RetainedCoin](../Dovetail/Examples/AuditRepairs/RetainedCoin.lean) certifies a reused private fair bit through the ordinary fixed-interface slot. |
| R11 | Implemented: finite failure and measure-zero perpetual failure under a certificate's own arena law. | [LeaderElectionCertificate](../Dovetail/Examples/LeaderElectionCertificate.lean), new `leader-election.json` manifest. The arena-to-recursion bridge is part of the certificate. |
| R12 | Implemented: retained exact Bitcoin chain accounting is now explicitly required by the Bitcoin certificate. | `chain/exact-issuance-accounting`, discharged by `replay_exact_supply`; Bitcoin has 71 named requirements. Existing `utxo/removed-output-unavailable` is separately labeled as a local consumption invariant. |
| R13 | Implemented: assurance field documentation separates closed model certificates from subject-indexed deployment arguments and explains permitted dependency sets. | [Assurance](../Dovetail/Protocol/Assurance.lean). No artificial requirement that every valid proof use every listed premise. |
| R14 | Implemented: property guides, renamed requirements, auction/Bitcoin test counts, new manifests, umbrella imports and validation regression list updated together. | [Property reference](../docs/PROPERTY_REFERENCE.md), generated catalog/index, fourteen-model economic inventory, corrected Google snapshot comparison method. |
| R15 | Documented external boundary: both source pins retained; no unsupported live exposure or reviewer-confirmation claim. | Existing pinned evidence; [availability record](evidence/implementation-validation-2026-10-12/external-evidence.json). |
| R16 | Retained implementation, included in full validation: import-header fingerprint guard and its regression suite. | `scripts/dovetail.py`, `tests/test_source_fingerprint.py`; audits remain excluded from production imports/proof counts. |
| R17 | Implemented: manifest `requirement_notes` supplies evidence kind and scope for selected requirements; generated catalog rejects notes with unmatched names. | `scripts/documentation.py`, annotated manifests and this caller map. These are explanatory metadata, not a closed property taxonomy or proof of semantic adequacy. |
| R18 | Documented external boundary: atomic durable append and durable treasury retention are visible assumptions. | `AuctionServer` verifies volatile preparation, replay and materialized consistency. Participatory budgeting's restart retains its declared state. A physical storage realization still requires separate evidence. |

## Canonical meaning and important qualifications

Transaction commitment follows the participant-level safety and progress
components in [Gray–Lamport, §2](https://arxiv.org/pdf/cs/0408036). Commit validity
uses **past preparation**, since a committed participant need no longer have a
current “prepared” status. Progress conditions are per participant, avoiding an
unconditional termination demand on a permanently failed participant. Under
failure-free execution all participants satisfy those progress assumptions.
Atomic visibility of application effects remains an additional contract.

General Bayesian ExPostIC compares deviations with opponents' recommended
strategies. Direct private-value mechanisms over the full report/type domain
are a familiar special case where ex-post IC and DSIC coincide; see
[Bergemann–Morris, Appendix A.1](https://www.cs.cmu.edu/~sandholm/cs15-892F13/ex%20post%20implementation.GEB08.pdf).
Additional messages such as abstention require their own coverage; the sealed
mechanism's dominance definition includes the missing-report option.

Honest-at-decision agreement is a **stronger adaptive variant**, not a universal
replacement for the conventional forever-correct interpretation. The new
runtime adapter records corruption admitted before actions and does not expose
the specification log to the attacker. The requester must bind event extraction
to the application's actual decision events. Agreement alone is not validity or
termination. The reachable examples show both interpretations explicitly.

The memory lift fixes memory types and initialization in the request. Its run
bridge applies to all controller move policies with that initialization. Every
such scheduled controller has an exact embedding; arbitrary lifted profiles can
also act while inactive, making that attacker class an over-approximation.
A different initialization law or observation interface needs a different
request/bridge. This is not a claim of equivalence with every controller model.

Assurance's randomized attack bound is a real execution expectation with a
proved summability obligation. Its strategic baseline is the all-join,
no-timeout, four-round payoff 6. The more general attack bound alone does not
establish equilibrium for a different environment, horizon or utility.

Bitcoin's equation accounts for **amounts**. It is not a global uniqueness proof
for coin lifetimes or a ban on outpoint recreation. Existing UTXO removal and
uniqueness results retain their exact local scope. No additional Bitcoin
consensus rules were invented to obtain a stronger-sounding theorem.

## API changes and artifacts

The owner explicitly chose direct API changes without backward-compatibility
aliases. Removed `NoArbitrage`, `EventualConsistency`, and the auction/combinatorial
`no_deficit` aliases. The bounded threat-context and adaptive-request definitions
are now directly named `BoundedConfidentiality`; their callers and bridge theorem
names are migrated. These certificate report labels changed:

- `payments/no-deficit` → `payments/nonnegative-revenue` (combinatorial auction).
- `payments/escrow-conservation` → `payments/escrow-accounting-identity` (same bundle).
- `price/no-arbitrage-band` → `price/band-rearrangement` (stablecoin).

New manifests cover leader election and retained private randomness. The latter
uses the fixed-interface specification constructor but is still a self-declared
model check unless an external requester seals that policy. Neither new manifest
claims an audited deployment assumption package. `ORIGINAL_FORMALIZATION.md` is
preserved. Historical audit witnesses remain outside production imports and counts.

The Google comparison README now distinguishes the recorded 659 matching returned
paragraphs from the full structured export. Five nonempty blocks remain
unexplained, and the raw comparison inputs/script were not preserved. No cause or
fresh live-document equality is asserted.

## Validation

The baseline full resource-limited pipeline passed: 316 production modules,
41 manifests and 515 named requirements; the axiom audit accepted 13,522 safe
Dovetail declarations, and kernel replay checked 13,426 distinct production
declaration names. The [recorded fingerprint and results](evidence/implementation-validation-2026-10-12/validation.json)
identify this baseline before the five additional GDoc follow-ups. The six
JavaScript model tests pass.
An initial full run was intentionally interrupted to add the named Bitcoin
requirement and the failure-free progress connection. A subsequent run caught a
stale Python assertion expecting 33 auction requirements; it was updated to
check report/list consistency and the new named per-account requirement. Both
logs are preserved. The next run passed the build, axiom audit and all regressions,
then was intentionally stopped during kernel replay to apply the owner's removal
of compatibility aliases. Its log is preserved as `validation-before-alias-removal.log`;
the completed baseline above uses the direct API.

The preview remains served by `dovetail-proof-explorer.service` and forwarded over
Tailscale at **http://vps.taile8ac7a.ts.net:8765** (fallback
**http://100.70.60.26:8765**). Browser calculations are illustrations, not proof
checking or deployment attestation.

## Additional GDoc follow-ups

The owner's five additional requests are tracked in the
[GDoc implementation follow-up](GDOC_FOLLOWUPS_2026-10-12.md): general safety and
history adapters, complete accounting-name migration, execution IR using the
context outside option, reusable finality and irreversible completion, and the
single existing implementation specification API. Its validation evidence is
separate from the completed baseline above.

The five follow-ups also passed: 316-module build, axiom audit of 13,533 safe
Dovetail declarations, all 25 normal Lean regression/documentation commands,
six Python integration suites, and kernel replay of all 41 certificates and
their proof dependencies (515 requirements). The
[follow-up record](GDOC_FOLLOWUPS_2026-10-12.md) identifies the final source hash
and distinguishes this certificate replay from the earlier every-module replay.
