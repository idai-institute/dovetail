# Deep proof and formalization audit

Audited baseline: `1978a86`, 20 September 2026. The specification is
[ORIGINAL_FORMALIZATION.md](ORIGINAL_FORMALIZATION.md). This review covers all
149 production Lean modules (12,790 lines), their shared definitions and proof
bridges, all 16 protocol manifests, and the verification pipeline.

**Result:** no forbidden axiom, unfinished production proof, or contradiction of
an existing theorem was found. The mathematical trust check passed. The important
remaining concerns are the scope of the modeled scheduler, adversaries and
primitive contracts. Several stronger interpretations are demonstrably false.
The findings below distinguish these from incorrect Lean proofs.

This is a review, not a proof that every English intention has been formalized
correctly. Production definitions and proofs were not changed during the audit.

## Findings and priorities

| ID | Priority | Kind | Finding |
|---|---|---|---|
| A1 | Medium | Modeling coverage | The default network environment cannot remember its own scheduling decisions; deterministic round-robin scheduling is unrepresentable. |
| A2 | Low | Audit coverage | The routine axiom audit selects namespace roots, leaving a gap for unused private declarations or declarations outside that namespace. The stronger audit passed for the current repository. |
| A3 | Low | Documentation | Older topic guides omit later CAS history and adaptive privacy results, and the auction guide does not explain the current v3 package layer. |

No finding establishes that an existing auction, quorum, privacy-composition or
mechanism theorem has a false conclusion. In particular, the counterexamples in
the next section do **not** refute those theorems.

### A1: The default network scheduler is stationary

Locations: [Core.lean](../Dovetail/Core.lean),
[Network.lean](../Dovetail/Protocol/Network.lean), lines 125–137;
[Controllers.lean](../Dovetail/Controllers.lean), lines 13–36.

`Arena.Environment` is an observation-to-PMF function. `Network.arena` sets
`EnvView := Unit` and always observes `()`. Consequently every environment in
this particular arena selects the same distribution over ports on every step.
It cannot remember that it just scheduled port 0 and deterministically schedule
port 1 next. With fresh independent draws, this is a stationary randomized
scheduler, not a general blind scheduler with private recall.

The checked witnesses `Scheduling.scheduler_has_no_recall` and
`Scheduling.deterministic_round_robin_is_unrepresentable` make the restriction
explicit. The quorum and committee arenas also use a unit environment view.
The concurrent arena's allocation-counter view likewise does not automatically
provide a scheduler with its own history.

There is a related integration obligation: `controllerNext` samples an environment
action, but `Activation.active` receives the preceding history, not that sampled
action. Running every controller on every network step lets an unselected port
update its memory and count global ticks. The witness
`Scheduling.unselected_port_counts_a_global_step` demonstrates this. Merely
hiding queues in the observation does not hide these activation opportunities.

**Impact:** probability, timing, fairness and information-flow analyses must not
treat this default arena as covering arbitrary history-dependent asynchronous
scheduling. The original specification explicitly calls for nonanticipating
scheduler policies and no unintended visibility of hidden steps.

**Existing proofs remain valid:** universal transition invariants and supported-path
safety arguments cover the permitted transitions regardless of these probability
restrictions. A full-support stationary scheduler can admit all finite scheduling
sequences; that does not give it every history-dependent probability law. The
auction's enabled-round environment has a different, explicit scope.

**Recommended repair:** provide a scheduler with retained memory or an explicit
scheduling phase that records the selected activation before local controllers
move. Give the scheduler its own past decisions without exposing protected
payloads. Prove that unactivated controllers retain memory, and preserve the
current all-schedule safety proofs. The generic arena can encode such a model;
the default network adapter does not currently supply it.

### A2: Select audit roots by source module as well as namespace

Location: [Audit.lean](../Audit.lean), lines 70–87.

The current root filter is `name.getRoot == Dovetail`. Lean private names start
with `_private`. Private declarations reached through an audited public
declaration are checked recursively, but an unused private declaration is not
necessarily visited. A declaration added outside the namespace has the same
problem. This is a coverage gap in a whole-library cleanliness check, not an
exploit of the dependency check for an exported theorem.

[DeepAuditTrust.lean](../review/DeepAuditTrust.lean) selects declarations by their
originating module and checks their dependency closures. It covers **6,295 safe
declarations**, including **733 additional audit roots**, and passed with Lean's
import trust level set to zero. Additional roots are not all additional uncovered
dependencies: many were already reached recursively. The output records that
distinction: **232 declarations were outside the previous dependency closure**.

**Recommended repair:** use this module-origin check in the routine validator.
Retain the existing prohibition on nonstandard axioms. No forbidden axiom was
found in the additional declarations.

### A3: Reconcile current and historical coverage descriptions

[STRESS_TESTS.md](STRESS_TESTS.md), section 7, discusses the CAS state invariant
without pointing to `CAS.all_execution_histories`, which now proves ordinary
linearizability for the two pre-invoked operations, including pending calls.
Strong linearizability is still a separate obligation.

Section 18 describes fixed independent randomized-response repetitions without
pointing to the later adaptive pure-DP and finite-first-release approximate-DP
composition rules. Those rules now exist; optimal general composition still does
not. [AUCTION_PIPELINE.md](AUCTION_PIPELINE.md), its structured-assurance section,
explains v2 but omits the current v3 package audit selected by the default manifest.

These are maintenance omissions that can produce an outdated readiness assessment.
The current [readiness assessment](READINESS.md), [assumption guide](ASSUMPTIONS.md)
and [theory guide](THEORY_EXTENSIONS.md) are more accurate. The older
[semantic review](SEMANTIC_REVIEW.md) explicitly labels its original findings as
historical; those resolved findings were not counted as current bugs.

## Checked boundaries that must not become stronger claims

### All supplied hardware packages can hold while a transition leaks a secret

Locations: [AssumptionContracts.lean](../Dovetail/Protocol/AssumptionContracts.lean)
and [TheoreticalAssumptions.lean](../Dovetail/Examples/TheoreticalAssumptions.lean).

The audit constructs a platform whose interference preserves code and payload
but adds the secret payload to the public version counter. Observations return
only that counter. This platform satisfies **all five registered predicates**:
code integrity, payload integrity, no rollback, observation boundary and bounded
responsiveness. Two initially public-equivalent states become distinguishable
after the same interference action.

The witness `Hardware.all_packages_still_allow_a_transition_leak` proves this
directly. `ObservationBoundary` constrains observation of a single state; it
does not require transitions to preserve public equivalence. `NoRollback`
permits secret-dependent increases. Consequently even combining
`untampered-hardware` and `confidential-hardware` does not prove execution privacy.

This limitation is acknowledged in the assumption guide, but the combined witness
is stronger than the existing test that merely omits confidentiality. Prefer a
name such as `observation-boundary` for this package, or add a relational transition
contract and a trace-privacy theorem before presenting it as confidential hardware.
The auction's separate execution-level simulation is not affected.

### The sealing primitive exposes a plaintext membership oracle

Location: [Hardware.lean](../Dovetail/Primitives/Hardware.lean), lines 46–58.

`sealing` accepts a plaintext `Value` as the adversarial restore selector and
reveals whether it belongs to the snapshot list. With a single Boolean secret,
one query for `false` recovers the entire secret: the returned bit is its negation.
`Hardware.restore_guess_recovers_secret` and `Hardware.sealing_is_not_confidential`
prove this against the actual primitive's PMF semantics.

The source calls this an integrity model and the historical review already warns
about this interface. Its authenticity/rollback theorems are valid. It is not a
confidential sealed-storage abstraction. For that use, introduce opaque snapshot
handles and a justified leakage contract, then prove the intended secrecy property.
The phrase “not the secret value” in the leakage comment should not be read as
meaning that the output cannot reveal the secret indirectly.

### Concurrent arena deviations schedule installed code

Location: [Concurrent.lean](../Dovetail/Protocol/Concurrent.lean), especially the
`arena` definition.

Initial root programs are parameters of the arena. A principal's action is a task
identifier. Changing its arena strategy selects owned tasks to schedule; it does
not replace their code with arbitrary adversarial programs. The generic freshness
theorem separately quantifies over arbitrary initial code, which is a useful and
valid safety result. It is not a deviation-preserving compiler theorem for arbitrary
program replacement, as envisaged by the original design.

The resumable `Process`/`CoalitionProcess` layer does have arbitrary-memory controller
representation and execution bridges. Those results must not be silently transferred
to `Concurrent.Code`. Channel capabilities also do not authorize external service
calls: every task can use the supplied service interface. Both restrictions are
documented. A future concurrent incentive/security theorem needs the missing program
deviation interface and explicit service-call ownership.

### Auction progress and full-lifetime privacy use different execution scopes

Locations: [AuctionDisclosure.lean](../Dovetail/Examples/AuctionDisclosure.lean),
[AuctionRealization.lean](../Dovetail/Examples/AuctionRealization.lean),
[AuctionEnvironment.lean](../Dovetail/Examples/AuctionEnvironment.lean),
[AuctionCosts.lean](../Dovetail/Examples/AuctionCosts.lean).

The full-lifetime simulation is substantive: it covers all finite observation
transcripts and arbitrary retained coalition memory, with a causal winner/price
release. Its environment supplies enabled rounds and truthful outsiders. The
durable-server realization preserves that round interface exactly.

The timed layer permits failed preparations, crashes, recovery and delay before
each successful recover/prepare/commit window. Its deadline is proved for three
such windows under a length bound. It does not derive successful windows from a
general network or crash scheduler. Similarly, timed incentive bounds require
truthful outsider reports in the first committed batch. There is no single theorem
covering arbitrary interruptible network executions, their timing observations,
adaptive bidder behavior and all the privacy/incentive claims together.

These are explicitly conditional results, not circular Lean proofs or proof holes.
The structured service-window assumption is stronger than merely bounding the
number of crashes. Keep it in the theorem statement and user-facing claim.

### Assumption policies cover declared names, not the entire threat model

Only the auction and protected-register manifests use v3. The other **14 of 16**
manifests have no package-policy coverage; strict checking correctly rejects them.
Their mathematical proof dependencies are still audited.

The two v3 model certificates have empty external dependency lists because they
prove facts about fixed reference models. Conditional platform arguments carry
separate dependencies. Banning a registered premise does not remove a trusted
transition or observation rule already built into a model definition. Nor does
it prohibit an equivalent statement derivable from some other allowed premise.

`Requirement` stores an author-supplied proposition and a label. Its model parameter
does not force that proposition to express a particular named security property.
The checker certifies the proposition, not the English label. That extensibility
is intentional; semantic review of each requirement remains essential. I did not
find a current manifest replacing a promised positive guarantee with `True` or
an impossible premise.

## Review of the mathematical layers

| Layer | Review result and remaining obligations |
|---|---|
| Discrete operational semantics | PMFs are normalized; current player actions are independent unless correlation is explicitly modeled; types and declared views constrain decisions. Stateful controllers and pooled attackers retain private memory. Activation and scheduler observations remain model obligations. |
| Infinite and continuous probability | Finite PMF laws are connected to measurable kernel iteration and infinite-path marginals. Infinite privacy uses prefix laws, not merely equal one-time marginals. Expected utilities require summability/integrability. Continuous Bayesian conclusions are almost everywhere in own type. |
| Trace and history properties | Agreement and equivocation compare different times. History well-formedness enforces unique ordered event positions and sequential client order. Completions retain finished calls. Atomicity connects effects to decisions; resolution and finality are separate. Authentication requires earlier matching events. |
| Privacy rules | Couplings have both marginal obligations. Statistical distance is event based. Adaptive composition retains the first release when claiming transcript privacy. Approximate composition adds delta budgets and has an explicit finite-first-release restriction. Deniability remains possibilistic; computational admissibility needs a machine model. |
| Games and Bayesian incentives | Utilities are derived from execution in the operational adapters. Nash, dominance, Pareto/strict/transferable coalitions and supported Bayesian claims are separated. IR needs an outside option. General payoff-table interfaces still require a faithful instantiation. |
| Sequential rationality | Beliefs are supported on actual information cells and consistency uses Bayes posteriors of fully mixed trembles. Public decision time is explicit. Perfect recall and an extensive-form compiler/converse are not silently assumed proved. |
| Refinement and composition | Exact service realization preserves observations and all same-interface deviations. Approximate strategic transport accounts for both honest and deviation payoff errors. Progress-aware clocks exclude infinite internal stalling. Arbitrary concurrent composition does not follow from these interfaces. |
| Progress and resources | Ranking and geometric results retain their progress premises. The drift rule assumes an integrated drift inequality rather than extracting local conditional drift. Bellman bounds need a representation of every game deviation. Finite-code polynomial bounds require successful termination, not merely a fuel cutoff. |
| Assumptions and primitives | Domain assumptions are predicates passed as theorem premises. Joint witnesses rule out inconsistent registered premise sets. Signatures, storage, escrow and delivery remain ideal or conditional primitives; no extra domain axiom discharges them. |

## Example-by-example assessment

Shared sealed-mechanism results include binding admission, absorbing settlement,
actual interpreter/controller payoff agreement, coalition settlement under enabled
service, and pre-release adaptive privacy. The following rows concern additional
application claims. Finite examples stay finite even when a separate symbolic theorem
exists.

| Example | What the reviewed proofs actually establish / relevant boundary |
|---|---|
| Durable sealed auction | Four bidders, bids/values 0–3; funded settlement, replay/finality, active privacy, permitted disclosure simulation, arbitrary-memory unilateral incentives and zero-cost IR. Separate arbitrary-size natural-currency report theorem. Positive fees, collusion and outage have checked failure witnesses. |
| Procurement | Three suppliers, costs 0–4, reserve 4; truthful reporting/IR, lowest admitted cost and funded payment conservation. Delivery is trusted. A bidding ring can benefit. |
| Public project | Three residents, project cost 4; Clarke truthfulness, IR and efficient build choice. Sponsor-inclusive conservation correctly includes an external subsidy. |
| Sponsored search | Three advertisers, two click weights; VCG truthfulness, IR, feasible efficient allocation and funded payments. GSP is separately shown manipulable. |
| Housing | Three residents/houses, all six strict rankings; strategyproof serial dictatorship, no duplicate allocation and Pareto efficiency. Fixed enrollment/default ranking; not envy-freeness. |
| Facility location | Three residents, five sites; truthful median, minimum total absolute distance and two-resident interval robustness. Negative travel utility does not imply zero-outside-option IR. |
| Bilateral trade | Price 2 with funded money/item exchange; truthful accept/reject behavior and IR. Missed gains and midpoint-price manipulation are explicit. |
| Bandwidth | Two clients, bids 0–2, fixed value 3; recommended and unique pure report equilibrium, capacity, nonnegative shares and payment conservation. Uniqueness is not over all operational programs or mixed equilibria. |
| Congestion routing | Three demands; marginal toll makes all pure equilibria latency-optimal. Strict unilateral improvement dynamics converge; arbitrary stalling or simultaneous route changes are excluded. |
| Plurality | Three voters/candidates; maximum tally, majority winner and vote-count bound. Actual unilateral manipulation disproves truthful recommendation as a general incentive guarantee. |
| Peer prediction | Perfectly correlated Boolean prior; truthful best responses on its support and actual-memory bounds. Uninformative pooling is also an equilibrium. No general elicitation claim. |
| Quorum commit | Four validators/at most one configured Byzantine identity; authenticated vote-once guards yield persistent cross-time agreement. General quorum arithmetic extends safety to arbitrary finite counts. Delivered-vote scripts establish conditional progress; split honest votes can stall. |
| Committee handover | Joint checkpoint with persistent non-equivocating votes prevents the illustrated fork. This is the declared crash/omission scope, not Byzantine committee reconfiguration. The delivered-handover result is a concrete script. |
| Randomized survey | Actual sampler and collector transcript have pure epsilon = log 3 DP and 3/4 accuracy; two-release composition. Private randomness and absence of additional outputs are model choices. |
| Concurrent mailbox | Actual fork/join/message result, iteration, guessed-capability rejection and arbitrary-code/schedule freshness. See the code-replacement and scheduling boundaries above. |
| Protected register | Reference value preservation/version advancement plus conditional platform arguments. The packages do not themselves give trace confidentiality. |
| Assurance project | Fund/refund conservation, atomic outcome, bounded resolution, honest execution payoff and equilibrium; unique all-join SPE outcome for its reduced fixed-order game. No asynchronous wall-clock or physical project-delivery proof. |
| Token ring | Unique-token/mutual-exclusion invariant; termination under every checked periodic node permutation. Unfair scheduling can stall. |
| CAS / lost update | Closed reachable-state safety and ordinary linearizability of two pre-invoked CAS increments; an actual non-atomic lost-update prefix. No arbitrary-client-count or strong-linearizability theorem. |
| Two-phase commit / timeout | No mixed commit/abort in the guarded model; reachable coordinator-crash blocking; timeout variant has a mixed-outcome counterexample. |
| Atomic / split RPC | At-most-once effects with atomic effect/dedup state; a crash between the split operations permits duplicate effects. |
| G-counter | Finite validity, quiescent merge and general semilattice algebra. Byzantine snapshots are not authenticated by CRDT algebra. |
| TLS records / early data | Scoped valid-record order and replay examples; shared atomic dedup fixes the modeled duplicate effect. These are finite ideal-record models, not TLS implementation proofs. |
| HTTPS | Finite name/nonce/context checks and an actual earlier server-event correspondence in an ideal issuance model. No cryptographic forgery reduction or injective session theorem. |
| Blockchain | Ideal authenticated synchronous relay agreement, honest validity, quorum intersection, ledger conservation and replay protection; ordering incentives can still differ. No complete deployed consensus stack. |
| Fork log | No silent rejoin from a globally binding prefix map. The binding contract is stronger than bare signature provenance; authenticated equivocation must still be excluded or handled by the chosen IDs/protocol. |
| Leader election | Exact geometric failure probabilities and almost-sure termination, with a nonterminating support path. Almost sure is correctly distinguished from all-path termination. |
| One-time pad / Shamir | Exact finite privacy and reconstruction laws; key reuse and malformed-share failures. No key-disclosure deniability, verifiable sharing or general cryptographic implementation claim. |
| Beacon | Honest unbiased XOR and deposit-dependent reveal incentives; weak incentives permit selective-abort bias. |
| Older Vickrey / posted-price / congestion / sybil games | Correct bounded report-game claims and selected execution embeddings; coalition gain, inefficiency and identity-splitting examples retain their stated domains. |
| TEE wallet | Authentic rollback permits double spend; a stronger global durable version primitive prevents the modeled replay. Confidential sealing and physical hardware realization remain separate. |

## Evidence, reproducibility and limits

Checks completed successfully:

- `python3 -u scripts/validate.py`: all builds, finite certificate/catalog
  regeneration, 20 exploratory cases, semantic/automation/pipeline regressions,
  both compiled demos, 30 CLI tests, and all **206 requirement checks** across
  **16 manifests**.
- `lake env lean -t0 -j2 Audit.lean`: zero-trust import rechecking plus the ordinary
  5,562-root dependency audit.
- `lake env lean -t0 -j2 review/DeepAuditTrust.lean`: module-origin audit of
  **6,295** safe declarations, including private declarations.
- `lake env lean review/DeepAuditWitnesses.lean`: seven theorems (six boundary
  witnesses and their premise-satisfaction proof), with a recursive axiom audit
  of its **24** safe declarations.
- Source scan for handwritten `axiom`, `sorry`, `admit` proof holes,
  `native_decide`, unsafe/partial declarations and kernel-bypass annotations.
  No production occurrence was found. The function named `admit` is auction
  admission logic. Deliberately rejected proof holes/axioms occur in CLI fixtures.
- All 11 dependency worktrees had clean tracked files and matched their locked
  revisions at audit time.

The only permitted logical axiom dependencies are `propext`, `Classical.choice`
and `Quot.sound`. `decide +kernel` uses checked reduction; it is not
`native_decide`. Declarations include definitions and generated helpers, so the
counts above must not be advertised as thousands of distinct application theorems.
Likewise, the 206 checks include shared requirements instantiated in multiple models.

The supplementary scripts, outputs and per-module source hashes are under
[`review/`](../review/). The new scripts are independently runnable audit artifacts;
the baseline routine validator does not yet invoke them. The installed Lean kernel,
its standard foundations and the faithful interpretation of the checked model
remain part of the trust boundary. This run is local ARM64 evidence, not a claim
about a hosted CI run or a separately verified deployed implementation.

Manual review concentrated on definitions, quantifier order, nonvacuity, attacker
interfaces, utility construction, observation boundaries, requirement statements
and the proofs connecting representations. Kernel checking covered every loaded
proof; this was not a separate line-by-line reconstruction of every mathlib proof.
No production repair was made, so the new findings and suggested changes remain
reviewable without changing the meaning of existing certificates.
