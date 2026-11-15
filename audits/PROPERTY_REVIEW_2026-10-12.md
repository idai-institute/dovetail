# Property definition review — 2026-10-12

A read-only review of the Prop-valued specifications defined under `Dovetail/`,
checking each against its standard literature meaning. Findings are grouped as:

- **(a) formalization issues** — the Lean statement does not capture the intended
  concept (vacuity, wrong scope, unsatisfiability, missing parameters);
- **(b) general issues** — overclaiming names, duplicates, inconsistent guards,
  docstring/code mismatch;
- **(c) too generic / too specific** — caller-supplied parameters that let the
  property say almost nothing, or definitions hard-wired to one example.

## Scope and method

| Area | Files | Reviewer |
| --- | --- | --- |
| Generic properties | `Properties/*`, `Temporal`, `Progress`, `GameTheory`, `Utility`, `Refinement` | main pass |
| Consensus | `Consensus/**` | subagent |
| Mechanisms and finance | `Mechanisms/**`, `Finance/**`, `Institutions/**`, `Optimization/**`, `Bayesian`, `OperationalContext`, `PerfectInformation`, `FiniteGame`, `BoundedUtility` | subagent |
| Protocol, privacy, refinement | `Protocol/**`, `Refinement/**`, `Privacy/**`, `ThreatContext`, `AdaptivePrivacy`, `ApproximatePrivacy`, `ApproximateComposition`, `Enforcement`, `ExpectedTime`, `Resources`, `Primitives/**`, `Requests/**` | subagent |

Nothing was built or run. The **Status** column records how far each finding
was checked:

- **verified**: confirmed by reading the code in the main pass.
- **spot-checked**: a subagent finding whose key lines were re-read in the main pass.
- **agent**: a subagent finding that was not independently re-checked.

### Overall assessment

The central definitions are sound and match the literature:

- Nash, dominance and DSIC;
- interim IC/IR in `Bayesian.lean`, where interim utilities are derived from the declared prior;
- Bracha reliable-broadcast `Correct`;
- FJR (Peters, Pierczyński and Skowron 2021);
- Clarke/VCG and Moulin cost sharing;
- the infinite-path absorption bridge;
- `StrategicRefinement` and `CoalitionRefinement` transport.

The problems cluster in three places:

1. generic definitions that are never instantiated, so none has been shown satisfiable;
2. the threat and privacy wrappers, where a caller can choose a degenerate coalition, horizon or activation;
3. parts of Finance and Consensus that hold by construction.

## (a) Formalization issues

### A1. `CounterfactualAccountability` is unsatisfiable for contingent behaviours — medium, verified

[`Properties/Trace.lean:132`](../Dovetail/Properties/Trace.lean). `blamed` is a
function of the actual trace, but the set of minimal repairs depends on
counterfactual behaviour that the trace does not show.

Counterexample: suppose either player's deviation alone causes a violation.

- **Actual A:** player 1 deviates. Player 2 runs "deviate iff player 1 deviated".
  Repairing {1} also makes player 2 behave honestly, so the minimal repairs are {{1}, {2}}.
- **Actual A′:** player 1 deviates. Player 2 runs "always deviate". The trace is
  identical to A. Repairing {1} leaves player 2 deviating, so the only minimal
  repair is {{1, 2}}.

Both A and A′ produce the same trace, so `blamed` must return both answers at
once. No such `blamed` exists. The definition currently has no users.

### A2. `ReleasePolicy.Confidential` can be satisfied by protecting no one — medium, spot-checked

[`Privacy/Specification.lean:13`](../Dovetail/Privacy/Specification.lean).
`advertised` and `alternatives` do not require a nonempty coalition, and
`ThreatContext.empty_allowed` makes ∅ always admissible.

With `protects C t := C = ∅`, the empty coalition's observation is constant:

- the type projection and the per-round views are functions on an empty domain;
- the transcript length is fixed;
- the attacker's memory has no input to depend on.

So `Confidential` holds for every model. The docstring says the witnesses rule
out a promise with no protected alternatives, but they do not rule out a promise
made to no adversary.

### A3. `AdaptiveReleasePolicy.Confidential` can be satisfied at time 0 — medium, agent

[`Privacy/AdaptiveSpecification.lean:16`](../Dovetail/Privacy/AdaptiveSpecification.lean).
Take `protects t := t = 0`. The record's own guard already requires
`initialObservation x = initialObservation y`, so the time-0 observation laws
coincide for every machine.

### A4. "Confidentiality" is silently bounded by the utility horizon — medium, agent

Affected: [`ThreatContext.lean:51`](../Dovetail/ThreatContext.lean) and
`Protocol/AdaptiveThreat.lean:207` (`time ≤ horizon`), and the `scope` field of `ReleasePolicy`.

- The privacy horizon is the same number as the utility horizon. With
  `horizon = 0`, only the initial views are protected.
- This contradicts `Protocol/Verification.lean:40`, which says a time-limited
  statement must name its horizon.
- The sibling `Safety` (`ThreatContext.lean:38`) quantifies over all times.

### A5. `Model.Confidentiality` / `ConfidentialUntil` compare marginal views — low-medium, agent

[`Protocol/Verification.lean:36`](../Dovetail/Protocol/Verification.lean), via
`Controllers.lean:78`. At each time these compare only the law of the current
coalition view plus memory. Memory updates only on active rounds.

Counterexample with `active := fun _ => false`: show a uniform bit `r`, then
`r xor b`. Each view on its own is uniform, so the property holds, but together
the two views reveal `b`.

`ThreatContext.Confidentiality` compares the full view history and is not affected.
No current certificate is affected, because every use passes `active := true`.

### A6. Assurance dependency reports cannot be meaningful — medium, spot-checked

[`Protocol/Assurance.lean:41`](../Dovetail/Protocol/Assurance.lean).

- `Certificate bundle` does not mention the subject, so `inhabited` plus `certify`
  yields the certificate unconditionally.
- Banning a listed dependency therefore rejects a claim that is in fact unconditional.
- Every example uses `certify _ _ := certificate` with `certificateDependencies := []`.
- The module docstring's claim of "proof-connected dependency reports" overclaims.

### A7. `NoArbitrage` is a tautology — medium, verified

[`Finance/Stablecoin/Collateral.lean:164`](../Dovetail/Finance/Stablecoin/Collateral.lean).

- The definition is literally `1 − p ≤ friction ∧ p − 1 ≤ friction`.
- Nothing connects it to `mint`, `redeem`, fees, or redemption availability.
- The docstring and `docs/STABLECOINS.md` describe it as derived from executable arbitrage.
- `peg_band` and `frictionless_peg` restate the definition.
- The certified `price/no-arbitrage-band` requirement (`Examples/Stablecoin.lean:98`) restates its own premise.

### A8. The Terra run game has a dominant action, not run dynamics — medium, verified

[`Finance/Stablecoin/Run.lean:88`](../Dovetail/Finance/Stablecoin/Run.lean).
Payoffs are `earlyCash = 1/2`, `sharedCash = 5/12`, `lateCash = 1/3`. Exiting
gains exactly `1/12 − carry` whatever the other holder does. Consequently:

- The "unique Nash equilibrium" is a dominant-strategy result.
- A self-fulfilling (Diamond–Dybvig) run with multiple equilibria cannot occur.
- At `carry = 1/12` every profile is Nash.
- `Crash` (`:46`) is a closed fact about hard-coded states.

### A9. `Sealed.IndividuallyRational` hard-codes a zero outside option — medium, verified

[`Mechanisms/Sealed.lean:102`](../Dovetail/Mechanisms/Sealed.lean). IR is
`0 ≤ reportUtility values honest i`, not a comparison with the payoff from
abstaining.

Counterexample: a mechanism that pays 1 to anyone reporting `none` and 0
otherwise satisfies IR, although abstaining is strictly better.

`OperationalContext.outside` (`OperationalContext.lean:16`) is documented as
binding outside options, but no property reads it.

### A10. Bitcoin has no no-double-spend or chain-level conservation property — medium, spot-checked

[`Consensus/Bitcoin/Chain.lean:195`](../Dovetail/Consensus/Bitcoin/Chain.lean).
`Monetary` is `unique utxo ∧ balance ≤ allowance`, an upper bound only. Two kinds
of incorrect executor still satisfy it:

- one that spends a coin twice, with the second spend's value counted as unclaimed fees;
- one that silently deletes coins.

Only the per-transaction `transaction_conservation` exists (`UTXO.lean:233`).
`freshId` checks only the current UTXO set, so a spent outpoint can be recreated.
That matches Bitcoin's BIP30 rule, but a global no-double-spend statement would
need a hash assumption.

### A11. Reconfiguration never exercises the handover — medium, spot-checked

[`Consensus/Reconfiguration.lean:29`](../Dovetail/Consensus/Reconfiguration.lean).

- `NewQuorum` appears in the transition guards (`:41`, `:44`), but `Safe` and the
  safety proofs never use it. Every decision still needs an old-committee quorum.
- `agreement` (`:126`) follows from 2-of-3 intersection within `{0,1,2}` with
  `faults = ∅`. Deleting the `NewQuorum` conjuncts would leave every theorem provable.
- The old committee never retires.
- The module is also hard-coded: `Fin 4`, `Bool`, and the literal `height = 7`
  instead of `config.height`.

### A12. Mining-growth premises are unrealistic in both directions — medium, agent

`Consensus/Bitcoin/MiningGrowth.lean:117` (`QueryCoverage`) and `:170` (`quarter_rate`).

- One caller-supplied `controller` plays both honest miner and adversary.
- With `powLimit = 2^224 − 1`, the per-trial success probability is at most about
  2⁻³², so the δ = 1/2 premise cannot hold under realistic hashing.
- The only witness (`tests/BitcoinMiningRegressions.lean:33`) uses a `Unit` seed
  and δ = 0, so the probability bound becomes a deterministic statement.
- A fixed `now` bounds chain length, so the results are finite-horizon only.

### A13. `CoalitionModel` admits vacuous deviation spaces — low-medium, verified

[`GameTheory.lean:76`](../Dovetail/GameTheory.lean). `Deviation C` may be `Empty`,
and `payoff` is not tied to `G`. As a result, `NoMemberGain`, `NoParetoGain`,
`Transferable` and `NoAllStrictGain` can hold trivially.

Fix: require an embedding of replacement profiles `τ` with
`OutsideUnchanged C σ τ`, whose payoff equals `G.payoff τ`.

### A14. Game-theory helpers not tied to their game — low-medium, verified

- `FullImplementation` (`GameTheory.lean:68`) takes an arbitrary `equilibrium`
  predicate rather than `G.Nash`. It uses `G` only for the profile type.
- `InterimIncentiveInequality` and `InterimParticipationInequality` (`:122`, `:126`)
  take a free `interim` function that is not derived from `B.payoff` or a prior.
  `Bayesian.lean` has the correctly derived versions.

### A15. Byzantine correctness cannot state input validity; activation weakens faults — low-medium, verified/agent

`Properties/Protocol.lean:44` (`ByzantineCorrect`), `Controllers.lean:104`
(`StatefulByzantineCorrect`), and `Model.Byzantine` (`Protocol/Verification.lean:31`).

- `correct B ρ` never receives the private types `θ`. Validity ("the output is
  some honest input") is therefore expressible only if `State` happens to store `θ`.
- The activation predicate `active` is chosen by the caller. With
  `active := fun _ => false` the faults become idle/crash faults and the attacker is passive.
- `ThreatContext.Incentive` (`ThreatContext.lean:79`) enforces `active = true`,
  but `ThreatContext.Safety`, `Byzantine` and `Confidentiality` do not, and neither
  does `AdaptiveThreat`'s `Machine.Context.active`.

### A16. Atomicity requires simultaneous effects — low-medium, verified

`AllOrNoneEffects` and `Atomicity` ([`Properties/Trace.lean:144`, `:150`](../Dovetail/Properties/Trace.lean)).

- All-or-none is required at every single state. No distributed implementation
  can satisfy this at the concrete level, because participants apply effects at
  different times.
- Outcomes are not stable: `aborted` at time `t` followed by `committed` at `t+1` is allowed.

### A17. `EventualConsistency` is wrong in both directions — low-medium, verified

[`Properties/Trace.lean:26`](../Dovetail/Properties/Trace.lean).

- It requires honest views to agree at every time after some point. That is
  unsatisfiable with ongoing writes and propagation delay.
- It never requires convergence to a value that reflects the updates. Constant
  views satisfy it.

Standard eventual consistency instead requires that once updates stop, views converge.

### A18. Smaller semantic gaps — low

| Definition | Issue | Status |
| --- | --- | --- |
| `EvidenceSound` (`Properties/Trace.lean:72`) | `occurred c ρ` ranges over the whole trace, so evidence available at `t` may certify an event that happens later. Use `Once`. | verified |
| `NonRepudiation`, `Accountability` (`:79`, `:87`) | `available` is global. There is no holder or verifier, so "the counterparty holds verifiable evidence" is not expressed. | verified |
| `Freshness` (`:168`) | `created : Key → ℕ` is independent of the trace, so creation time is fixed externally rather than observed. | verified |
| `WeakFairness`, `StrongFairness` (`:50`, `:52`) | `taken : S → Prop` is a state predicate, not a transition. Taking an action is expressible only if the state records the last action. | verified |
| `Processes.game` (`Protocol/ProcessGame.lean:8`) | Deviations reuse the profile's fixed `Memory i`. With `Unit`, `Nash` rules out only memoryless deviations, which is weaker than `Model.Incentive`. | agent |
| `ServiceRefinement.program_equilibrium` (`Protocol/Game.lean:29`) | The concrete observer is `observe ∘ project`, which projects away concrete-only, payoff-relevant state. `OpenRefinement`'s docstring forbids exactly this pattern. | agent |
| `Model.Incentive idle` (`Protocol/Verification.lean:55`) | Runs with `active := true`, so the `idle` parameter has no effect. | agent |
| `GeneralQuorum.agreement` (`Consensus/GeneralQuorum.lean:135`) | `threshold = n + 1` satisfies the premise, but then nothing ever decides. There is no reachability theorem, and `standard_threshold` is unconnected arithmetic. | agent |
| `Endogenous.Admissible` (`Finance/Stablecoin/Endogenous.lean:53`) | It requires exactly next-state `Covered`, which makes `conditional_no_default` nearly circular. `shares` and `equityIssued` are never read, so dilution and death-spiral feedback are absent. | agent |
| `ServedCoalitionResistance` (`Mechanisms/CostSharing/Protocol.lean:117`) | `∑ transfer = 0` cancels, so quantifying over transfers adds nothing beyond `served_memory_no_gain`. | agent |
| Recovery (`Consensus/ReliableBroadcast/Recovery.lean:7`) | Receives are always available, so messages land in crashed nodes' inboxes. This effectively assumes retransmission. | agent |
| Fair-run existence (`Consensus/ReliableBroadcast/CountableSchedules.lean`) | Proved only for `Encodable` payloads. Liveness fields may be vacuous otherwise, contrary to the docs' "do not require countability". | agent |
| `Hardware.sealing` (`Primitives/Hardware.lean:49`) | The leakage `decide (value ∈ snapshots)` reveals sealed values when the value space is small. `versionStore.interfere` is the identity, so "stall" is not modelled. | agent |
| `Responsive` (`Protocol/AssumptionContracts.lean:18`) | No one-to-one matching, so one response satisfies unboundedly many earlier identical requests. | agent |
| Pendle models (`Finance/EconomicRisk/Usd3PendleMorpho.lean:195`, `FxsavePendleMorpho.lean:53`) | These compare a time-discounted oracle with undiscounted maturity value. The "exact gap" statements depend on this mixed convention. | agent |

### A19. Economic-risk results that hold by construction — low, agent

- `Fraxlend.redeposit` (`Finance/EconomicRisk/Fraxlend.lean:50`) and
  `Vesu.deadbandUpdate` (`Vesu.lean:47`) are identity functions.
  `fraxlend/redeposit-preserves-updated-rate` holds by `rfl`.
- Unused `_recovery` / `_fxUsdPrice` arguments make the oracle invariants vacuous
  `rfl`s in `MoriniMorpho:14`, `AguaMorpho:13`, `EutblMorpho:14`,
  `FxsavePendleMorpho:44` and `Usd3PendleMorpho:74`. In `SusdvMorpho:26` the
  oracle never reads `recoveryPrice`.
- The "oracle-healthy" conjunct `¬ limit < debt` holds by construction wherever
  `debt := limit`.
- In `MapleMorpho.oracle_can_hide_exit_insolvency` (`:92`), the first conjunct
  `¬ borrowLimit < borrowLimit` is a tautology. `State` has no debt field, yet
  the docstring mentions debt.
- `maxLeveredShortfall` and `discountAcquisitionProfit` are the same expression.
- `Clearpool.solvent_borrower_can_be_warned` (`:77`) encodes solvency as
  `debt ≤ netWorth`, where `netWorth` is only echoed from hypothesis to conclusion.

## (b) General issues

**B1. About 34 generic definitions have no users outside their defining file — verified.**

- *Trace properties:* `EventualConsistency`, `RequestFairness`, `CensorshipResistance(On)`,
  `Weak/StrongFairness`, `InjectiveAuthentication`, `EvidenceSound/Available`,
  `NonRepudiation`, `MinimalRepair`, `EquivocationResistance/Detection`,
  `AllOrNoneEffects`, `TransactionResolution`, `ExclusiveResolution`, `Idempotence`,
  `ReplayResistance`, `Monotonicity`, `Finality`, `TimeBound`.
- *Privacy:* `StatisticalPrivacy`, `Deniability`, `DeniableAs`.
- *Game theory:* `StrongNash`, `ParetoCoalitionResistant`, `Efficient`,
  `Weak/FullImplementation`, `ExPostIC`, `InterimIncentive/ParticipationInequality`,
  `BudgetBalanced`, `NoDeficit`.

None of these has been shown satisfiable by a nontrivial model, which is how A1,
A16 and A17 went unnoticed. `docs/PROPERTY_REFERENCE.md` presents them alongside
the exercised definitions.

**B2. Names that overclaim:**

- `RequestFairness` and `CensorshipResistance` are literal aliases of
  `Availability`; nothing about ordering, starvation relative to others, or an
  adversarial proposer.
- `Termination` is an alias of `Liveness`, which is itself `Eventually`, a
  guarantee property rather than Alpern–Schneider liveness.
- `NoArbitrage` (A7).
- `Reconfiguration` (A11).
- `MeasuredStuttering`: its only stuttering construction, `clockTransport`, is
  circular, and `MarkovRefinement` is lockstep.

**B3. Inconsistent guards between sibling definitions:**

- `StrongNash` and `ParetoCoalitionResistant` have no size bound `k`;
  `TransferableCoalitionResistant` and `CoalitionModel.*` do.
- `Bayesian.InterimIR` (`:46`) lacks the `0 ≤ ε` guard of `BayesianIC` (`:42`).
- Fault bounds differ:
  - reliable broadcast uses `Resilient` (bound `f`, `3f < n`);
  - `GeneralQuorum` relates the threshold to the actual `|faults|`;
  - `Quorum` hard-codes `faults.card ≤ 1`.
- The `active` guard differs across the `ThreatContext` siblings (A15).
- Coalitions are represented three ways: unbounded `Set`
  (`Sealed.ExpectedCoalitionResistance`), `Finset`, and `k`-bounded `Finset`.

**B4. Duplicates:**

- Four identical snapshot `Agreement`s: `Quorum:48`, `GeneralQuorum:53`,
  `Reconfiguration:51` and `ReliableBroadcast/Safety:259`. They quantify over all
  nodes, while `Properties.Agreement` quantifies over honest nodes.
- `Quorum` is `GeneralQuorum` at n = 4 with no connecting theorem.
- `QuorumCoalitions.AllCoalitionsAgree` copies `GeneralQuorum.coalition_cross_time_agreement`.
- `Schedules.lean` is largely subsumed by `CountableSchedules.lean`.
- `Contracts.isLocal` is the same as `Fairness.localTask`.
- `ReportNash` is `∀ values, ReportNashAt values`.
- `HonestRegistration` repeats three fields of `HonestOutside`.
- `Combinatorial/VCG.lean:13` re-implements Groves.
- `Terra.rescue_insufficient` is `no_universal_par_exit`.
- `PrivateSelection/Queries.lean:13` `adjacent` duplicates `Adjacency.OneReplacement`
  and is reflexive.
- There is no shared DSIC definition. `Sealed.Dominant`, `MultiUnit.DSIC`, and the
  Groves, VCG and CostSharing theorems each restate it.

**B5. Docstring and code mismatches:**

- RBC `Contracts.lean:25`: `networkConforms` plus `processorsConform` are exactly
  "the trace is a `Run`", but are described as weaker semantic premises.
- `Emulation` (`Primitives/Emulation.lean:55`) has no constraint on `error`.
- `Resources.boundedError` (`:147`) ignores the `steps` and `sessions` budgets.
- `Requirement M` (`Protocol/Verification.lean:80`) has a phantom `M`.

**B6. Coverage gaps:**

- `Fraxlend`, `Vesu`, `Huma` and `Midas` are missing from the results table in
  `docs/ECONOMIC_RISK_AUDITS.md`.
- Only `Fraxlend` has a certificate bundle, and it has no manifest.

## (c) Too generic / too specific

**Too generic:**

- `Accountability`: `faulty` is caller-supplied, so `faulty := univ` makes blame soundness trivial.
- `ComputationalIndistinguishable`: `admissible` is caller-supplied, and `⊥` makes it trivial.
- `ByzantineResistance`: `runs` has no link to a protocol.
- `Emulation`: with `error ≥ 1`, anything emulates anything.
- `GeneralQuorum.agreement`: see A18.
- `MiningGrowth` coverage: see A12.
- `ContinuationNash` and `Schemas.KTIncentiveBound` are documented as algebraic
  only; acceptable, but they should not appear among guarantees.

**Too specific:**

- `Quorum`, `Reconfiguration` and `QuorumCoalitions` are fixed at 4 nodes with `Bool` values.
- Every `EconomicRisk` `*Witness` is a closed numeric fact. In
  `Huma.LiveFivePercentWitness` the assets figure cancels algebraically.
- The Terra results reduce to one `lt_of_le_of_lt` over a caller-supplied budget.
- `StableBase.repayment_only_path_stays_bootstrap` models no path.
- The placeholder priors in `Combinatorial/Protocol.lean:82` and
  `CostSharing/Protocol.lean:59` are `PMF.pure 0`. Any future prior-based claim
  would collapse to a single profile.

## Suggested priorities

1. Require a nonempty coalition in `ReleasePolicy` / `AdaptiveReleasePolicy`
   (A2, A3), and name the horizon in every "Confidentiality" (A4).
2. Require `CoalitionModel` deviations to embed ordinary replacement profiles (A13).
3. Fix or remove `CounterfactualAccountability` (A1), `NoArbitrage` (A7),
   `Sealed.IndividuallyRational` (A9) and the `Assurance` dependency mechanism (A6).
4. For each definition in B1, add a regression that instantiates it nontrivially
   or remove it from `PROPERTY_REFERENCE.md`.
5. Add a chain-level no-double-spend and conservation property (A10), and make
   `Reconfiguration` retire the old committee (A11).
