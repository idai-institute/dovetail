# Assumptions, packages and policy

Domain assumptions are **typed theorem premises**, not additional Lean axioms. A
protocol theorem can say “for every platform satisfying these predicates, this
property holds.” A package groups named predicates. Allowing the package permits
reliance on them; it does not prove that a chosen platform satisfies them.

`Protocol/Assumptions.lean` extends the proof-connected assurance API. Each atom has a
name, description and `Subject → Prop` meaning. Each conditional argument carries a
proof receiving its declared premises. Packages have checked membership and unique
names; `AssumptionPackage.combine` forms a deduplicated union, with a proof that its
meaning is the conjunction of the component packages. An assurance record supplies a
witness that all its predicates can hold together, ruling out an inconsistent premise
set. Alternative, mutually inconsistent models should use separate assurance records.
Packages are scoped to one premise registry; reusable predicate constructors can be
instantiated across models, but matching names do not establish matching semantics.

## Packages supplied

| Manifest | Package | Exact members |
|---|---|---|
| `theoretical-assumptions.json` | `untampered-hardware` | `hardware/code-integrity`, `hardware/data-integrity`, `hardware/no-rollback` |
| Same | `confidential-hardware` | `hardware/observation-boundary` |
| Same | `responsive-participants` | `participants/bounded-response` |
| `sealed-auction.json` | `durable-state` | `atomic-durable-storage` |
| Same | `private-authenticated-service` | `authenticated-ports`, `sealed-server-observations` |
| Same | `responsive-service` | `bounded-service-windows` |
| Same | `funded-settlement` | `atomic-durable-storage`, `collectible-escrow` |
| `dining-cryptographers.json` | `conforming-installation` | `coins/each-party-reads-only-its-two`, `round/no-announcement-depends-on-another`, `party/code-conformance` |
| Same | `fair-coins` | `coins/uniform-and-independent` |
| Same | `agreed-broadcast` | `broadcast/transcript-agreement` |
| `market-maker.json` | `conforming-pool` | `pool/conforming-atomic-calls`, `pool/sound-start` |
| Same | `authenticated-port` | `port/authenticated-accounts` |
| Same | `external-price` | `price/pool-starts-in-line-with-the-external-price` |
| Same | `quiet-ordering` | `ordering/nothing-runs-before-the-trader` |
| Same | `cautious-oracle` | `oracle/never-above-the-external-price` |
| `commit-reveal-beacon.json` | `sound-commitments` | `commitment/hiding`, `commitment/binding` |
| Same | `honest-entropy` | `others/sum-of-the-other-values-uniform` |
| Same | `enforced-deposit` | `deposit/forfeited-as-posted` |
| Same | `dropped-withholder` | `rerun/withholder-is-dropped`, `rerun/fresh-values-in-a-round-run-again` |
| `transaction-fee.json` | `binding-bids` | `payment/included-user-pays-its-bid` |
| Same | `enforced-burn` | `burn/base-fee-burned` |
| Same | `demand-within-capacity` | `demand/honest-block-fits` |
| `selfish-mining.json` | `proportional-discovery` | `discovery/independent-draws`, `pool/discovers-at-its-hash-share` |
| Same | `known-tie-breaking` | `network/tie-breaking-fraction` |
| Same | `bounded-pool` | `pool/share-at-or-below-the-lower-threshold` |
| `timelock-swap.json` | `sound-locks` | `locks/same-hash`, `deadlines/participants-lock-expires-first` |
| Same | `one-way-hash` | `hash/no-secret-before-it-is-shown` |
| Same | `enforced-collateral` | `collateral/collected-as-posted` |
| Same | `enforced-pledge` | `pledge/collected-as-posted` |
| `schelling-oracle.json` | `collected-stake` | `stake/collected-as-posted` |
| Same | `kept-promise` | `bribe/paid-as-promised` |
| Same | `informed-voters` | `voters/know-the-answer` |
| `threshold-sharing.json` | `sound-points` | `points/distinct`, `points/nonzero` |
| Same | `trusted-dealer` | `dealer/shares-follow-the-scheme`, `dealer/uniform-coefficients` |
| Same | `private-channels` | `channels/each-share-reaches-only-its-holder` |
| `accountable-consensus.json` | `unforgeable-signatures` | `signatures/unforgeable` |
| Same | `delivered-evidence` | `evidence/reaches-the-enforcer` |
| Same | `bonded-stake` | `stake/still-bonded` |
| `randomised-agreement.json` | `synchronous-network` | `network/every-message-is-received-in-its-step` |
| Same | `bounded-faults` | `faults/at-most-one-process-deviates` |
| Same | `fair-coin` | `coin/each-value-at-least-a-half` |

The protected-register example gives these labels operational meanings. Interference
preserves code or payload, cannot decrease the version counter, or respects an explicit
public observation projection. Bounded responsiveness requires a response by a stated
future time. It does not constrain whether the message is truthful or helpful.

These contracts are intentionally separate. Checked counterexamples show a platform
that preserves code/data/version while leaking the payload, and another that responds
while corrupting the payload. Version monotonicity does not guarantee confidentiality,
correct execution, availability, or protection from malicious version increases.

`Protocol/AssumptionContracts.lean` also provides unbounded eventual responsiveness and
proves bounded responsiveness implies it. Applications must define requests and matching
responses precisely, including fresh request identifiers where needed. A single-state
observation boundary is a useful primitive contract; full transcript privacy still needs
an execution theorem. The existing auction has such a theorem.

## Checking a policy

V3 manifests add `assumption_audit` to the v2 fields. It must have type
`Verification.AssumptionAudit bundle`, and its assurance must definitionally equal the
manifest's assurance. Membership proofs, conditional proofs, witnesses and the entire
record are included in the recursive logical-axiom audit.

```sh
# Only bounded response may be assumed for this conditional claim.
python3 scripts/dovetail.py check protocols/theoretical-assumptions.json \
  --strict-assumptions --allow-package responsive-participants \
  --claim participants/eventual-response

# Integrity is permitted; banning rollback resistance rejects the version claim.
python3 scripts/dovetail.py check protocols/theoretical-assumptions.json \
  --allow-package untampered-hardware --ban-assumption hardware/no-rollback \
  --claim register/version-advances

# Check conservation without granting a secrecy assumption.
python3 scripts/dovetail.py check protocols/sealed-auction.json \
  --allow-package funded-settlement --claim deployment/escrow-conservation --json
```

The middle command is expected to fail. Repeat `--allow-assumption`, `--allow-package`,
`--ban-assumption`, `--ban-package` and `--claim` as needed. No domain assumption
is permitted by default. Allow flags explicitly populate the whitelist. Bans
override allowances. Without
`--claim`, policy checks all conditional arguments. With it, policy checks the selected
arguments and always the certificate's declared dependencies; the ordinary model
certificate and full assurance record are still kernel-checked. `--model-only`
selects no external conditional claims and still checks the certificate's own
premise dependencies. It cannot be combined with `--claim`. Unknown names fail.

This policy does not try to recognize circular reasoning by comparing strings or
formula shapes. Reviewers must inspect whether a premise merely restates the
conclusion, whether a dependency is physically justified, and whether important
assumptions are hidden in the model. A valid implication can still be uninformative.

V1 and v2 compatibility remains available. Their package-policy status is `not-audited`;
requesting a policy or `--strict-assumptions` rejects them. Strict mode requires typed
metadata; it does **not** certify completeness of the model's assumption inventory.
The JSON report records the allowed/banned sets, selected claims, required atoms and
dependency lists (`model-certificate` and `claim:<name>` keys cannot collide). Legacy `external-obligation` and `deployment_status` fields are retained
for compatibility; a premise can describe a wholly theoretical platform.

## What the audit establishes

There are three distinct layers:

1. **Logical axioms.** Recursive dependency checking permits only Lean's `propext`,
   `Classical.choice` and `Quot.sound`. `--ban-logical-axiom` can further restrict that
   list. There is no switch to accept an arbitrary new axiom. `sorryAx` and native
   decision axioms fail. These foundational dependencies are separate from hardware,
   scheduling and economic assumptions.
2. **Declared conditional premises.** Argument proofs receive evidence only through
   their declared dependency list. Package/policy checking controls those names.
   Dependencies are sound upper bounds, not necessarily minimal: equivalent propositions
   or a stronger allowed premise may imply another predicate. Banning a name is not a
   theorem that no equivalent assumption is used anywhere in mathematics.
3. **Model choices.** Transition laws, observations, player domains, utilities, prior
   support and adversary restrictions are definitions. Prose in a manifest does not
   turn them into switchable premises. Changing one generally requires changing the
   model and rechecking its proofs. Neither Lean nor this registry proves that an
   English intention has been fully captured.

The joint witness prevents vacuous inconsistency, but does not prove that a particular
subject satisfies the premises. The reference register certificate is unconditional
about the reference model; its parameterized platform arguments are conditional.
The same distinction holds between the reference auction and its platform contracts.

## Audit of the current examples

The review covered the current manifests, corresponding model definitions and shared
execution bridges. It found no need for a new logical axiom. The principal semantic
boundaries are recorded below; **the ten v3 manifests have package policy coverage**.

| Models | Material assumptions and boundaries |
|---|---|
| Durable auction (v3) | Four operational bidders with bounded balances; sealed authenticated service and release boundary; funded transfers; progress windows and cost assumptions. Five typed platform predicates are checked conditionally. The general second-price theorem has a separate scope. |
| Protected register (v3) | Explicit interference and observation functions; independent integrity, rollback, observation and responsiveness predicates. The reference platform witnesses joint consistency. |
| Reliable broadcast (v3) | Raw trace conformance to authenticated persistent local transitions; static fault threshold; independently selectable honest-link and honest-processing fairness. Agreement does not require fairness or an honest source; totality requires fairness but not source honesty; unconditional validity additionally requires an honest valid source. Joint consistency has an explicit cyclic-scheduler witness. |
| Procurement, public project, sponsored search | Finite valuation/report spaces, quasilinear utilities, trusted allocation/delivery, funded settlement and appropriate reserve/sponsor balances. General Groves results are separately available; they do not automatically generalize these operational fixtures. |
| Facility location, housing | Binding enrollment, finite alternatives/preferences and specified defaults/priorities. Negative distance utility is not voluntary participation with a zero outside option. |
| Bilateral trade | Fixed price and escrowed item, finite buyer/seller types; trade efficiency is relative to the stated rule, not unrestricted efficient truthful budget-balanced trade. |
| Bandwidth market | Two fixed-demand clients, bounded bids and the specified proportional allocation. The checked equilibrium is not a dominant-strategy theorem. |
| Congestion routing | Three mandatory demands, explicit latency and toll functions. Convergence assumes strict unilateral improvement until equilibrium and persistence thereafter; arbitrary stalling or simultaneous moves are excluded. |
| Plurality | Three fixed voters/candidates, fixed tie-breaking, declared ranking utility; manipulation is a checked failure. |
| Peer prediction | Prior support contains perfectly correlated signals; incentives are prior-supported, not ex post for arbitrary signals. |
| All ten sealed economic examples | Ideal authenticated admission and atomic settlement, activation-dependent progress, privacy only before public settlement, stated utility bounds/integrability. No automatic sybil, coalition, bribery or unmodeled external-benefit guarantee. These are v1 model choices, not package-audited premises. |
| Quorum finality | Authenticated vote provenance, persistent honest vote-once guards, distinct signers and a configured fault set. The generalized theorem assumes quorum intersection. Safety alone gives no delivery/leader-election/termination theorem. |
| Committee handover | Persistent authenticated non-equivocating votes, including coordinated requests; omission/crash scope. The joint checkpoint repairs the illustrated fork but is not Byzantine reconfiguration in general. |
| Randomized survey | Private uniform seed and only the declared report released. Pure DP and accuracy concern that distribution, not auxiliary side channels. |
| Concurrent mailbox | Fixed economic principals and fixed initial task code, unbounded dynamic task/channel allocation, ideal services with the whole supplied call interface available to each task, runtime channel capabilities. Service-call authentication is separate. Arena deviations choose owned tasks to schedule; they do not replace task code. Generic freshness additionally quantifies over arbitrary initial code. Completion uses an explicit scheduler. |

Existing stress examples retain their detailed assumption inventory in
[STRESS_TESTS.md](../guides/STRESS_TESTS.md) and the checked [coverage catalog](../../stress/coverage.json).
They are covered by the library's logical-axiom audit, not automatically by the new
package policy. To make a structural choice switchable, parameterize the model, state
its precise predicate and prove the result from that predicate; copying its prose into
a package is insufficient.

The [reliable-broadcast guide](../guides/RELIABLE_BROADCAST.md) demonstrates a model-conformance
premise on raw traces. Unlike a subject carrying a proof of execution by construction,
its subject may violate the transition rules; the conditional guarantee must explicitly
receive evidence of conformance. Banning this premise rejects the guarantee. This does
not verify a physical network or make arbitrary structural edits automatically sound.

## Additional checked packages (2026-09-21)

Those three additional v3 manifests brought package-aware coverage to six manifests.
The shared-infrastructure development brought the total to seven, and the Bitcoin
consensus audit brought it to eight; fourteen older manifests retain their explicit
legacy status.

| Manifest | Packages | Conditional claim |
|---|---|---|
| `reliable-broadcast-integration.json` | `authenticated-session-network`, `durable-honest-processes` | `broadcast/generic-local-program-agreement` |
| `combinatorial-auction.json` | `verified-sealed-resource-service`, `quasilinear-bundle-values` | `allocation/deployed-report-DSIC` |
| `private-selection.json` | `exact-hidden-randomness`, `persistent-private-query-service` | `privacy/deployed-adaptive-transcript` |

The broadcast contract definitions are generic over committee size and payload type;
the CLI still reports a concrete representative. Initialization, authenticated transport,
local program execution/persistence, and the fault threshold are independent predicates.

The allocation subject supplies raw actual settlement and utility functions. Optimizer
correctness and DSIC are proved in the library; deployment equivalence to that settlement
and the actual quasilinear utility interpretation are separately audited obligations.

The privacy subject supplies raw response kernels and an observed transcript law.
Response-kernel equality and the full persistent-service observation law are independently
bannable. Score sensitivity, normalization, sampler equivalence and adaptive composition
are proved; none is an external assumption. The full observation premise excludes ticket
counts, timing and other extra channels: a concrete theorem proves that ticket-total
leakage destroys every finite pure-DP bound. Fresh randomness is represented by repeated
PMF sampling in the actual service law, not just by a claim about one response marginal.

All three assurances provide joint consistency witnesses and closed certificates. Empty
certificate dependency lists describe closed proofs of model/conditional statements;
they do not discharge the separately listed deployment obligations.

## Coalition-resistant shared infrastructure

The [shared-infrastructure guide](../guides/SHARED_INFRASTRUCTURE.md) describes the seventh v3
manifest. Its deployment subject contains raw correlated observation laws and actual
utility functions, with no incentive evidence built into their types. Three independent
premises support `coalitions/deployed-expected-Pareto-resistance`:

| Premise | What it constrains |
|---|---|
| `admission/fixed-authenticated-outsiders` | Fixed identities and resource needs; outsiders' reports cannot be changed by the coalition |
| `execution/verified-cost-sharing` | Supported served sets equal complete verified elimination on the admitted reports |
| `economics/excludable-value-without-side-transfers` | Actual utility is full service value minus prescribed charges, with no side transfers or externalities |

The `authenticated-shared-infrastructure` package collects the first two; the
`excludable-service-no-side-transfers` package contains the third. Tests ban each atom
independently. A reference subject witnesses their joint consistency. None assumes
coalition resistance itself: the conditional theorem derives it from these predicates
and the proved algorithm, including correlated randomization at fixed true values.

Resource-share cross-monotonicity and exact budget balance are proved from public
nonnegative activation costs. Strong coalition resistance is neither introduced as an
axiom nor substituted for a conformance contract. The no-transfer and fixed-type scope
are material: checked bribery and ex-ante insurance witnesses demonstrate failures when
those economic conditions change. Separate secession resistance permits internal transfers
because its conclusion concerns aggregate utility from independent provision.

The closed certificate also proves a stronger transferable reporting result for coalitions
contained in the truthful served set: every member's expected utility is bounded even if
accomplices accept losses, so balanced internal transfers cannot create aggregate gain.
This condition is a checked membership predicate about the algorithm's truthful output,
not an assumption of resistance. It excludes the unserved accomplice in the bribery witness.

## Bitcoin evaluator and race-law packages

The [Bitcoin guide](../bitcoin/BITCOIN.md) describes the eighth v3 manifest. Its node package
requires an external final-state law to agree with the formal replay verifier for every
adaptive DSL client. Its mining package requires the finite endpoint laws of the isolated
IID fixed-difficulty race. Neither premise asserts the supply bound or catch-up inequality;
the conditional arguments derive those conclusions from the checked model theorems.
The race package does not connect the IID walk to network execution or export the separate
infinite-path event theorem.

## Public-budget treasury package

The [participatory-budgeting development](../research/PARTICIPATORY_BUDGETING.md)
exports `atomic-durable-treasury`, containing two independently bannable predicates:

| Premise | Constrains |
| --- | --- |
| `treasury/initial-state` | The supplied platform's actual genesis state equals the specified outcome/ledger/cash/credit state |
| `treasury/atomic-durable-steps` | Its actual dependent-reply operations equal the reference handler, including restart durability |

`treasury/deployed-conservation` needs both. `treasury/deployed-retry-rejection`
needs only the operation predicate. The subject is raw state and operations,
with no safety proof hidden in its fields. A reference supplies a joint witness;
the generic `platform_client_valid` transfer theorem covers all finite elections.
The reported package is instantiated at the majority/minority election.

These contracts are strong implementation-conformance obligations, not proofs
that storage or banks satisfy them. Voter eligibility, accepted ballots, costs
and accounts remain fixed model inputs. FJR and settlement safety are derived
inside the reference semantics without domain axioms. Regression witnesses show
that correct operations do not repair an invalid initial balance and that a
restart which forgets payment records can enable duplicate transfers.
