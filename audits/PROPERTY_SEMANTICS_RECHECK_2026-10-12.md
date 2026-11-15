# Property semantics review — independent recheck, 2026-10-12

## Assessment and scope

The clearest formalization gap is that the older confidentiality adapter can
accept an observation sequence that reveals a secret. Other significant issues
concern the usefulness of the guarantees: privacy promises can cover only time
zero; the price-band theorem does not connect its premise to executable
arbitrage; and certificate dependencies cannot express a deployment-dependent
certificate in the current `Assurance` type.

This review separates **(a) missing or mismatched semantics**, **(b) API and
reporting issues**, and **(c) excessive generality or specificity**. A valid
conditional theorem is not defective merely because its assumptions matter.
Likewise, a deliberately weak building block need not incorporate every stronger
property; the finding is whether a caller can tell what remains to be proved.
None of these findings demonstrates an inconsistent Lean kernel or a false
proved theorem.

Reviewed against commit `f1d131d9ba6f2dbfc84a998e47f8ec70d9428952` plus the working
tree present at review time, including the untracked economic-risk modules.
The pre-existing [property review](PROPERTY_REVIEW_2026-10-12.md) is preserved.
Its findings were treated as leads, not established facts; corrections appear
below. This pass did not use subagents.

| Coverage | Sources examined |
| --- | --- |
| Generic specifications | All four `Properties/` modules; `Temporal`, `Progress`, `GameTheory`, `Bayesian`, `OperationalContext`, `Controllers`, `Online`, `Sequential`, `ContinuousBayesian` |
| Operational specifications | `Protocol/Verification`, `ThreatContext`, `Protocol/AdaptiveThreat`, both release-policy modules, `Protocol/Assurance`, `Protocol/Assumptions`, `Protocol/AssumptionContracts` |
| Refinement and adversaries | `Protocol/Game`, `Protocol/ProcessGame`, `Protocol/OpenRefinement`, stuttering/fair/measured refinement, computational-privacy adapter, `Primitives/Emulation` |
| Domain checks | Reliable-broadcast correctness/contracts/recovery/schedules; quorum and handover definitions; Bitcoin monetary accounting and mining-growth premises; sealed mechanisms; multi-unit DSIC; public-budgeting requirements; stablecoin properties; selected economic-risk definitions and certificates |
| Uses and intent | Property reference/ranking, relevant manifests, example certificates, and semantic/audit regression sources |

This is a specification review, not a complete proof replay, a deployed-protocol
audit, or an exhaustive review of every arithmetic and implementation module.
No claims about external contracts, financial markets, or historical events were
independently verified. `experiments/` is outside the evidence boundary.

## (a) Formalization issues

### A1. Snapshot confidentiality misses correlations across inactive rounds

**Priority: high for future uses of this adapter.**

Sources: [Controllers.lean](../Dovetail/Controllers.lean), lines 56–92;
[Protocol/Verification.lean](../Dovetail/Protocol/Verification.lean), lines 36–49.

`ActiveConfidentiality`, and hence `Model.Confidentiality` and
`Model.ConfidentialUntil`, compare `coalitionView`: own inputs, the **current**
view, and retained memory. `coalitionNext` does not update memory when `active`
is false. Quantifying over every memory type therefore does not ensure that
earlier observations are remembered.

Concrete counterexample: a passive observer has a fixed own input. Initialization
chooses a uniform bit `r`, independently of its initial memory. The arena ignores
actions and exposes `r` in one round and `r xor secret` in the next, then a
constant forever. Set `active := fun _ => false`. Every individual view has the
same law for both secrets, and memory remains independent of `r`. Thus the old
property holds for every attacker, while the two observations together recover
the secret exactly. The companion checks prove equality of the two uniform
snapshot tables and exact recovery from their pairs; the embedding into the
old controller API is a source-level argument, not a compiled arena example.

**Impact:** this adapter alone cannot establish full-transcript passive privacy
for an arena whose views are snapshots and whose observer can see inactive
rounds. The auction and sealed-mechanism uses examined explicitly enable attacks
at every round; this finding does not refute their certificates.

**Recommendation:** use the complete transcript observation already implemented
in `ThreatContext.observation`, or require a proved sufficient-history observer.
Changing the observation must also trigger migration of the older adapters and
their proofs. Restricting activation is not a substitute for retaining views.

### A2. The reviewed privacy promises still admit protection only at time zero

**Priority: medium; inadequate nonvacuity guard.**

Sources: [Privacy/Specification.lean](../Dovetail/Privacy/Specification.lean),
lines 13–24; [Privacy/AdaptiveSpecification.lean](../Dovetail/Privacy/AdaptiveSpecification.lean),
lines 16–40; [Protocol/AdaptiveThreat.lean](../Dovetail/Protocol/AdaptiveThreat.lean),
lines 95–100 and 207–212.

`advertised` requires some protected scope, but does not require a scope after
an interaction. For the adaptive policy, choose `protects t := t = 0`. Its
comparison already assumes equality of `initialObservation` laws. The law at
time zero is a fixed probabilistic transformation of that initial observation,
so confidentiality follows automatically for **every** attacker. A machine can
have hidden initial secrets and publish them completely on its first step.
`time_zero_release_is_automatic` in the companion proves the general implication.

The static policy also permits `protects C t := C = ∅ ∧ t = 0`. When the input
domain has two different secrets with the same release, `alternatives` is
satisfied. The empty coalition has no own inputs or views, the initial transcript
has fixed length, and its initialization law is identical across inputs. This
protects no actual reader of a public output.

**Recommendation:** make the intended coalition, public observer, and required
post-interaction horizon part of the request; validate `protects` against those
requirements. Requiring just `time > 0` is insufficient if all useful work happens
later, and requiring a nonempty coalition is inappropriate for some external
observer models. The guard should express the application's promised coverage.

### A3. Different APIs silently give “Confidentiality” different time scopes

**Priority: medium; scope mismatch.**

Sources: [Controllers.lean](../Dovetail/Controllers.lean):84;
[ThreatContext.lean](../Dovetail/ThreatContext.lean):51;
[Protocol/AdaptiveThreat.lean](../Dovetail/Protocol/AdaptiveThreat.lean):207;
[OperationalContext.lean](../Dovetail/OperationalContext.lean):14.

The old adapter quantifies over every finite time. `ThreatContext.Confidentiality`
and adaptive `Request.Confidentiality` stop at `context.horizon`/`R.horizon`.
In the static context, this is also the payoff evaluation horizon. Moving an
incentive evaluation earlier therefore weakens privacy without changing the
privacy declaration. Adjacent safety definitions still cover every time.

This is especially easy to misread because `Model.ConfidentialUntil` explicitly
names its bound and its docstring rejects unqualified names for time-limited
privacy. A protocol private until round 2 and leaking at round 3 can satisfy the
new unqualified property with horizon 2.

**Recommendation:** distinguish bounded and all-time confidentiality in names
and reports, and separate the privacy horizon from the utility horizon.

### A4. Generic Byzantine correctness cannot directly mention the input profile

**Priority: medium; missing specification parameter.**

Sources: [Properties/Protocol.lean](../Dovetail/Properties/Protocol.lean):44;
[Controllers.lean](../Dovetail/Controllers.lean):104;
[ThreatContext.lean](../Dovetail/ThreatContext.lean):42.

These adapters quantify over `θ`, but the supplied `correct`/`property` receives
only the fault set and trace. An input-validity requirement such as “if all
honest inputs equal v, any decision equals v” is not directly expressible when
the private types are not recoverable from the history. For example, an arena
with a constant initial state and no input-recording events loses that connection.

This does not prevent particular protocols from proving validity: reliable
broadcast puts its input in `Config`, and a caller can arrange a state encoding
or use a more explicit proposition. It limits the purportedly generic adapter.

**Recommendation:** add an input-indexed variant with
`correct : Types → FaultSet → Trace Hist → Prop`, retaining the existing adapter
as the specialization that ignores inputs.

### A5. Evidence soundness has no “already happened” obligation

**Priority: low to medium, depending on the intended evidence contract.**

Source: [Properties/Trace.lean](../Dovetail/Properties/Trace.lean), lines 72–82.

`EvidenceSound` requires `occurred c ρ`, where `occurred` receives the entire
trace, not the observation time. Evidence available at time 0 can therefore
certify an action first occurring at time 100, if `occurred` means “eventually
occurred.” `NonRepudiation` inherits this behavior. Nor does evidence availability
identify a holder/verifier unless that is encoded into `S` or `Evidence`.

**Recommendation:** keep this as whole-trace claim soundness if that is intended;
add a past-action version requiring `Temporal.Once (acted c) ρ t`, and a
holder-indexed variant for receipts. Test that a receipt cannot precede its action.

## (b) General and reporting issues

### B1. The price band is encoded in `NoArbitrage`, not derived from execution

**Priority: medium; concrete docstring/claim mismatch.**

Sources: [Finance/Stablecoin/Collateral.lean](../Dovetail/Finance/Stablecoin/Collateral.lean),
lines 161–176; [Examples/Stablecoin.lean](../Dovetail/Examples/Stablecoin.lean):98;
[STABLECOINS.md](../docs/STABLECOINS.md), lines 221–224.

`NoArbitrage price friction` is exactly
`1 - price ≤ friction ∧ price - 1 ≤ friction`. It is logically equivalent to the
conclusion of `peg_band`; the companion proves this equivalence. There is no
trade, enabledness, mint/redeem transition, cash requirement, size, or payoff in
the premise. The docstring's connection to *executable* arbitrage is missing.

The predicate is **not a tautology**: many price/friction pairs fail it. The issue
is that the claimed economic-to-operational bridge reduces to a rearrangement
of the assumed band. The certified `price/no-arbitrage-band` inherits that scope.

**Recommendation:** call this premise `UnitTradeProfitBounds` or `PriceBand`, or
derive it from feasible trading strategies and their realized profits. Include a
disabled-redemption case to show why price bounds cannot follow from solvency.

### B2. `Assurance` certificates are closed model facts, not deployment-indexed conclusions

**Priority: medium; representational limitation, not an unsound dependency audit.**

Sources: [Protocol/Assurance.lean](../Dovetail/Protocol/Assurance.lean), lines 24–48;
[Protocol/Assumptions.lean](../Dovetail/Protocol/Assumptions.lean), lines 3–6.

`certify` returns `Certificate bundle`, which is independent of its `subject`.
`inhabited` supplies one subject satisfying every premise. Consequently any
`Assurance bundle` yields `Certificate bundle` without assumptions about the
deployment under discussion. `assurance_implies_closed_certificate` proves this
directly. Nonempty `certificateDependencies` can be conservative metadata but
cannot make this particular conclusion contingent on a real deployment.

There is an important qualification: `Argument.conclusion : Subject → Prop`
**does** express meaningful conditional deployment claims. The assumptions
module explicitly says dependency lists are upper bounds, not minimal sets.
Rejecting an overdeclared banned dependency is therefore consistent with that
policy; it is not evidence of a false proof.

**Recommendation:** report model certificates separately from subject-indexed
deployment arguments. If the final certificate is intended to certify a specific
deployment, index its bundle/conclusion by that subject. Do not describe the
current record as proving the premises true for an actual installation.

### B3. The DSIC guide points to a weaker, general `ExPostIC` predicate

**Priority: medium for consumers of the property catalog.**

Sources: [GameTheory.lean](../Dovetail/GameTheory.lean), lines 118–120;
[property ranking](../docs/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md), lines 147–160.

`BayesianGame.ExPostIC σ` holds other players at `σ_j(θ_j)`. `Dominant` instead
quantifies over arbitrary opponent strategies. They agree for suitable direct
report mechanisms, but the generic `BayesianGame` record does not require the
recommended policies to cover the whole strategy space.

For example, give two players a single private type and actions A/B. Recommend
A to both. Give a player payoff 1 only when both choose B, and 0 otherwise.
The recommendation is ex-post IC (deviating alone against A does not help),
but A is not dominant against B. The ranking's DSIC section should not list
generic `ExPostIC` without explaining the direct-mechanism restriction.

**Recommendation:** distinguish ex-post equilibrium from dominant-strategy IC;
provide a direct-report specialization or a bridge with the necessary coverage
and utility assumptions. Existing `Sealed.Dominant` and `MultiUnit.DSIC` correctly
quantify over arbitrary other reports.

### B4. Sealed-mechanism IR fixes the outside option to zero

**Priority: medium for extension/reuse; current zero-normalized examples need not be wrong.**

Sources: [Mechanisms/Sealed.lean](../Dovetail/Mechanisms/Sealed.lean):102, 214;
[OperationalContext.lean](../Dovetail/OperationalContext.lean):16;
[GameTheory.lean](../Dovetail/GameTheory.lean):27, 41.

`Sealed.IndividuallyRational` means nonnegative truthful utility. The sealed
context sets `outside := 0`; the general operational context stores an outside
option but exposes no matching participation adapter alongside `MemoryNash`.
Thus it is easy to change a context's outside option without changing any
participation proposition.

The companion supplies a sealed mechanism paying 1 for abstention and 0 for
truthful submission. It satisfies this IR predicate although abstention is
strictly better. This is a witness about **IR alone**, not a claim that the same
mechanism satisfies `Dominant`, or that the existing mechanism proofs fail.

**Recommendation:** offer `IndividuallyRationalAgainst outside` and an
execution-derived participation adapter. Preserve the current version under an
explicit zero-outside-option convention; use `nash_ir` when abstention implements
the required benchmark.

## (c) Properties too generic or too specific for some advertised uses

### C1. Arbitrary coalition deviation interfaces need a completeness bridge

**Priority: medium; excessive freedom at the abstraction boundary.**

Source: [GameTheory.lean](../Dovetail/GameTheory.lean), lines 73–95.

`CoalitionModel.Deviation C` can be empty, and its payoff is independent of
`G.payoff`. The companion proves `NoMemberGain` for every coalition bound using
empty deviations, while the same baseline is not even Nash in the underlying
one-player game. Merely making deviations inhabited would not fix this: they
could contain only the honest move.

The docstring already warns that execution/feasibility must be supplied; this is
a deliberately generic algebraic interface, not a kernel error. Existing
`Examples/Assurance.outcomeCoalitions` uses an overapproximation of outcome laws,
and the sealed coalition library separately derives payoffs from executions.
Those constructions should not be discredited by the empty-interface example.

**Recommendation:** package a representation theorem covering every intended
operational attack. For comparison with ordinary Nash, additionally embed every
unilateral strategy replacement with the same payoff. Do not force all strategy
replacements into intentionally resource-restricted adversary models.

### C2. `EventualConsistency` means permanent agreement, not delivery of updates

**Priority: medium; stronger in one dimension, weaker in another.**

Source: [Properties/Trace.lean](../Dovetail/Properties/Trace.lean):26.

The property asks for one cutoff after which all honest views are equal at every
time. Two replicas with version counters `t + 1` and `t` deliver every numbered
update after finite delay but never satisfy it. The companion proves both facts.
Conversely, two replicas that always return zero satisfy the property without
reflecting any writes, since there is no update semantics in the definition.

The reference accurately states the formula; the issue is using the conventional
name for only one chosen convergence requirement.

**Recommendation:** rename the existing predicate `EventuallyAlwaysAgree`, then
offer a quiescence-conditional convergence property and, where needed, eventual
delivery plus equal-update-set convergence linked to actual update histories.

### C3. Atomicity and finality are separate building blocks, easy to overread

**Priority: low to medium; useful at the right abstraction level.**

Source: [Properties/Trace.lean](../Dovetail/Properties/Trace.lean), lines 144–175.

`Atomicity` requires all participants' effects at the same state and connects
them to commitment. This fits an atomic ledger abstraction. It does not fit
raw asynchronous local application times without an abstract visibility
projection. It also permits abort at time 0 followed by commitment and all
effects at time 1; the companion proves this reversal is accepted.

`Finality` is persistence only. A predicate saying every value is finalized at
every time satisfies it, including two conflicting values for the same key.
The companion proves that instance too. Single-valuedness/agreement is a
separate obligation.

The reference explicitly separates atomicity from temporal finality and
resolution. These are **not** undocumented proof bugs.

**Recommendation:** keep the primitives but add an application-level transaction
contract combining atomic effects, stable exclusive decisions, and resolution.
Expose a named nonconflicting-finality bundle. Explain the abstract/concrete
visibility choice next to asynchronous uses.

### C4. Counterfactual blame requires trace-identifiable repairs

**Priority: medium for prospective accountability models; satisfiable but restrictive.**

Source: [Properties/Trace.lean](../Dovetail/Properties/Trace.lean), lines 97–136.

`CounterfactualAccountability` asks a function of the trace to recover exactly
the minimal behavior repairs. Therefore behavior profiles with identical traces
must have identical minimal repair sets. The companion proves this necessary
condition as `accountability_requires_identifiability`.

A concrete obstruction: player 1 deviates; player 2 either copies player 1's
deviation or always deviates. The trace records both deviating in either case;
a violation occurs if either deviates. In the copying profile the unique minimal
repair is `{1}`. In the always-deviate profile it is `{1,2}`. No trace-only
classifier distinguishes them. Repairing `{2}` alone leaves player 1 deviating
in both cases, so it is not a repair.

This does **not** make the specification intrinsically wrong or universally
unsatisfiable: [tests/AuditRegressions.lean](../tests/AuditRegressions.lean):75
already contains a positive exact classifier.

**Recommendation:** document identifiability as a modeling obligation; provide a
realizability result for finite players under that condition. For partially
observed behavior, consider sound incomplete blame or sets of possible causes,
rather than assuming exact recovery from insufficient evidence.

### C5. Several domain “properties” are narrow abstractions or closed scenarios

**Priority: medium for discoverability and reuse, not evidence of invalid proofs.**

| Property / source | What it actually supplies | Useful next step |
| --- | --- | --- |
| [Reconfiguration](../Dovetail/Consensus/Reconfiguration.lean):11–51, 126 | One fixed `Fin 4`/`Bool`/height-7, fault-free voting handover. Every installed/decided value inherits an old-committee witness; safety can be proved without the new-quorum conjuncts. There is no retired-old-committee state or repeated epoch sequence. | Keep as a scenario; parameterize committees, epochs and values, and prove a retirement/progress scenario if offering a general reconfiguration API. The new-quorum guard can still be meaningful operational policy even when redundant for safety. |
| [MiningGrowth.QueryCoverage / quarter_rate](../Dovetail/Consensus/Bitcoin/MiningGrowth.lean):117, 170 | A general conditional lower-tail theorem plus a numerical specialization assuming at least half the candidate samples validate at every relevant state. It does not derive that rate from the chosen hash function or controller. | Present `chainwork_lower_tail` with its explicit failure parameter as the reusable theorem; supply a nontrivial sampler/coverage witness before treating `quarter_rate` as a calibrated mining guarantee. No claim here that its premise is impossible for the arbitrary primitives/seeds it accepts. |
| [Stablecoin.Run.Crash](../Dovetail/Finance/Stablecoin/Run.lean):46, 88–121 | A closed two-holder stress scenario. Exit gains `1/12 - carry` over waiting regardless of the other action, so the result is a dominant-action liquidation incentive. | Call it a run witness, as the module already does. Parameterize liquidity, claim size and continuation values for a reusable frontier. It does not model a self-fulfilling choice between strict run/no-run equilibria. |
| [Fraxlend rate persistence](../Dovetail/Finance/EconomicRisk/Fraxlend.lean):42–57; [PT oracle invariance](../Dovetail/Finance/EconomicRisk/FxsavePendleMorpho.lean):44–50 | `redeposit` leaves the stored rate unchanged by definition; the PT oracle ignores the impairment argument by definition. These prove consequences of an abstraction, not that deployed code realizes it. | Keep source-to-model correspondence as a separate obligation and label these requirements as abstraction laws. Add transitions for the omitted feedback only when making claims about it. |
| [Midas.MFOneForkWitness](../Dovetail/Finance/EconomicRisk/Midas.lean):12 | Arithmetic over fixed amounts and percentages. The numerical theorem cannot authenticate the claimed fork redemption in its docstring. | Link independently reviewable replay evidence; factor out a parameterized inequality and retain the numbers as a regression/example. |
| [MeasuredStuttering.clockTransport](../Dovetail/Refinement/MeasuredStuttering.lean):94–104 | Correct transport for a law defined by deterministic repetition of an abstract path. It does not construct the law of an independently specified random-retry implementation. | Retain the clock construction; add an implementation-derived random-time correspondence before advertising that stronger transport. Calling the existing construction circular would be misleading. |

### C6. The catalog does not consistently distinguish schema, instantiated claim and scenario

**Priority: low; recurring source of overinterpretation.**

Sources: [PROPERTY_REFERENCE.md](../docs/PROPERTY_REFERENCE.md),
[Protocol/Verification.lean](../Dovetail/Protocol/Verification.lean):80–113,
[Examples/EconomicRisks.lean](../Dovetail/Examples/EconomicRisks.lean):18–44.

`Requirement M` contains an arbitrary `Prop`; mentioning `M` in its type does not
force the proposition to depend on that model's runs. The economic-risk bundles
demonstrate this intentionally: their arena is inert and requirements discuss
separate economic definitions. Similarly, a generic `FullImplementation`
parameter can choose an equilibrium notion other than Nash. This extensibility
is useful, but the envelope alone cannot establish semantic linkage.

Some generic trace/privacy helpers have no application instantiations found in
the source search, while the same catalog also covers extensively connected
operational guarantees. “No uses” must not be equated with unsatisfiability or
zero test coverage: the repository has both positive and negative semantic
regressions, including exact counterfactual blame.

**Recommendation:** label catalog entries as schema, operational adapter,
instantiated certificate, or numeric scenario. For each major schema link a
positive model, an intended negative example, and the execution bridge. Prefer
the existing `FixedInterfaceRequest` and reviewed privacy adapters when their
stronger model linkage is needed, with the coverage qualifications above.

## Checks that did not warrant a finding

- `Satisfies` requires an execution satisfying the assumptions;
  `AvailabilityOn` witnesses each advertised trigger; `ComplexityBound` and
  `ByzantineResistance` require nonempty relevant execution families. These
  already address several common empty-domain mistakes. The conditional
  per-trace response predicate intentionally permits quiet executions.
- `Linearizable` retains completed calls, constrains real-time order and checks
  sequential legality. Pending-call completion is explicit. `ForkConsistent`
  exposes the local-history connection as `extendsLocal`; the online module
  distinguishes public histories from concrete execution prefixes.
- The Bayesian context computes posterior utilities from its declared prior and
  actual payoff, rather than accepting an unrelated utility table. `MemoryNashOn`
  requires nonempty types and integrability for every attack, so a divergent
  profitable attack cannot disappear behind an integrability antecedent.
- The privacy reference explicitly documents directed adjacency. The reviewed
  `Adjacency` wrapper adds symmetry and different neighboring inputs, and
  `Encoding.Indistinguishable` provides a concrete machine class. Those stronger
  adapters should be distinguished from the deliberately generic raw schemas.
- Reliable-broadcast `Correct` separates cross-time agreement, origin/input
  validity, finality and fair-run liveness, tied to the same transition system.
  Public-budgeting `Meets` combines feasibility, FJR and exhaustiveness; its
  allocator theorem and negative majority example give an execution/algorithm
  connection and a meaningful boundary. No mismatch was established in those
  definitions during this pass.

## Corrections to the earlier review

These affect how the existing review should be acted on:

1. **A1's repair example is incorrect as written.** If either deviation alone
   violates the property, repairing player 2 cannot fix player 1's deviation.
   C4 above gives the corrected example and a proved identifiability condition.
   The definition also has the positive classifier in `tests/AuditRegressions.lean`.
2. **A2's “holds for every model” needs qualification.** An empty coalition's
   memory can count activation events if `active` depends on hidden history.
   Empty inputs/views do not make every memory law constant. A2 above uses time
   zero, where that complication does not arise.
3. **A7 should not call `NoArbitrage` a tautology.** It is an assumed price band;
   the missing executable-arbitrage bridge is the actionable issue.
4. **A10 overlooks accounting already present.**
   [Bitcoin/Chain.lean](../Dovetail/Consensus/Bitcoin/Chain.lean):105 proves
   `execution_conservation` over a transaction list, including fees and burns;
   `seedCoinbase_accounting` feeds it into `connect_monetary`. `Monetary` itself
   is a supply upper bound, and `Scheduled` connects its allowance to height.
   A stronger chain-history theorem could still be useful, but arbitrary coin
   deletion/double spending cannot be inferred to be accepted by the actual
   executor merely because the final upper bound alone would permit it.
5. **A16 overstates impossibility and ignores the documented split.** Atomic
   abstractions can implement simultaneous visible effects; the library explicitly
   treats finality and resolution separately. C3 is a scope/usability finding.
6. **B5's missing error constraint is inaccurate.**
   [Primitives/Emulation.lean](../Dovetail/Primitives/Emulation.lean):61 explicitly
   requires nonnegative error. Smallness/negligibility remains a separate choice;
   an error bound of 1 is weak, but valid as a quantitative bound.
7. **Do not classify conditional constructions as false or circular just because
   the premise is strong.** This applies to clocked path laws, declared outside
   options, fixed fault thresholds, and the endogenous demand contract. The
   task is to expose the scope and test whether it matches the requested use.

## Validation and suggested order of work

The companion [PropertySemanticsChecks.lean](PropertySemanticsChecks.lean)
contains focused witnesses for accepted reversals/conflicts, delayed convergence,
snapshot correlations, empty deviations, certificate extraction, zero-based IR,
the price-band equivalence, blame identifiability, and automatic time-zero privacy.
It includes an axiom check permitting only `propext`, `Classical.choice`, and
`Quot.sound`. These audit declarations are not added to production imports or
production proof counts.

Validation completed successfully, with each proof invocation run separately
under the default 2 GiB process-tree limit, no swap, and one Lean thread:

```sh
python3 scripts/resource_limited_run.py -- lake build Dovetail.Properties.Trace Dovetail.Privacy.AdaptiveSpecification Dovetail.Protocol.Assurance Dovetail.Mechanisms.Sealed Dovetail.Finance.Stablecoin.Collateral
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 audits/PropertySemanticsChecks.lean
```

The targeted dependency build passed (replaying existing unused-section-variable
warnings in `KernelArena` and `InfiniteBridge`). The final witness check returned
exit code 0 and reported: **“Property semantic witness axiom audit passed for 28
declarations.”** All 42 local Markdown references resolve, and both new artifacts
pass whitespace checks. No production source was changed; a full production
build, `Audit.lean` run and kernel replay were not performed for this audit-only
addition. Findings without a companion theorem are source-level analyses, as
qualified in their text.

Recommended order:

1. Unify transcript semantics and make privacy coverage/horizons explicit (A1–A3).
2. Correct or complete the operational bridge for the price claim and distinguish
   model certificates from deployment conclusions (B1–B2).
3. Add input-indexed validity, outside-option participation and adversary coverage
   adapters (A4, B4, C1), then clarify the DSIC catalog entry (B3).
4. Add composed transaction/finality contracts and better classify narrow examples
   and generic schemas (C2–C6). Keep existing valid building blocks where useful.
