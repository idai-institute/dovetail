# Audit counterexamples

Standalone Lean files that check claims about Dovetail's definitions. They are
not part of the production `Dovetail` library, are not imported by
`Dovetail.lean`, and do not count toward certificates or proof totals.

Folders follow the property numbering of
[`docs/DOVETAIL_AUDIT.md`](../docs/DOVETAIL_AUDIT.md). Every file shows a
definition that holds for a clearly broken system. Lean proves no false
proposition; what's false is the definition's natural reading.

| Code | File | Shows | Checked by Angelo |
|---|---|---|---|
| 1 | `01-safety/SnapshotSafety.lean` | `Model.Safety` cannot see the **order** of states: "never rolls back" is inexpressible | no |
| 1 | `01-safety/InvisibleOutputs.lean` | `Model.Safety` cannot see **outputs**: conflicting client replies pass as safe | no |
| 2 | `02-agreement/Agreement.lean` | a fixed honest set cannot handle adaptive corruption: a real disagreement passes, or a harmless run fails | no |
| 4 | `04-finality/Finality.lean` | the property is fine, but a wrong `finalized` predicate lets conflicting or reorged blocks pass | no |
| 7 | `07-atomicity-transaction-resolution/Atomicity.lean` | an aborted payment takes effect later; committed effects vanish | no |
| 7 | `07-atomicity-transaction-resolution/TransactionResolution.lean` | a payment resolved once stays unresolved forever; aborting everything counts | yes |
| 7 | `07-atomicity-transaction-resolution/ExclusiveResolution.lean` | a payment is both aborted and committed; Alice pays twice | yes |
| 7 | `07-atomicity-transaction-resolution/TransientResolution.lean` | all three hold while a commit is reversed | no |
| 10 | `10-dominant-strategy/Dominant.lean` | the property is fine, but a restricted strategy space makes a non-truthful auction look truthful | no |
| 10 | `10-dominant-strategy/ExPostIC.lean` | `ExPostIC` is correct but weaker than dominance: truth can be optimal only when others are truthful | no |
| 11 | `11-nash/Nash.lean` | Nash notions are fine, but `FullImplementation` trusts its `equilibrium` argument and `RobustNash` sees only up to the horizon | no |
| 12 | `12-coalition/Coalition.lean` | `CoalitionModel` is not tied to the game: an empty deviation space makes the prisoner's dilemma "coalition-resistant" | no |
| 13 | `13-participation/Participation.lean` | the outside option is a free input: any value works, opportunity cost is inexpressible, and a sealed mechanism that pays abstainers passes IR | no |

Run a file with the resource limiter (see `AGENTS.md`), after `lake build`:

```sh
python3 scripts/resource_limited_run.py -- lake env lean -j1 audit/<folder>/<File>.lean
```

Every printed theorem depends on at most `propext`, `Classical.choice` and
`Quot.sound`.

## 1. Safety

`Verification.Model.Safety` (`Dovetail/Protocol/Verification.lean`) checks an
invariant on `History.current h`, the **latest state only**.

### `SnapshotSafety.lean`: order is invisible

- `counter 0 1` (runs 0, 1, 1, …) and `counter 1 0` (runs 1, 0, 0, …) reach the
  same states `{0, 1}`, so every invariant gives them the same verdict
  (`same_snapshot_verdict`). Only the second rolls back.
- `no_snapshot_invariant`: no `I : ℕ → Prop` makes `Model.Safety I` mean
  "no rollback" for all counters.
- `certificate_not_no_rollback`: a certificate labelled `safety/no-rollback`
  (actually proving `state ≤ 1`) passes for `counter 1 0`, which rolls back.

**Fix:** `logged_expresses`: with state `(prev, cur)`, the invariant
`prev ≤ cur` captures no rollback. Checking whole histories (`HistSafety`)
avoids changing the model.

### `InvisibleOutputs.lean`: outputs are invisible

Two replicas share a commit slot (first commit wins). `buggy` replies with its
own proposal instead of the committed value; its states match the correct version.

- `buggy_safe`, `buggy_cross_time`: replica states agree, at each instant and
  across whole histories.
- `buggy_conflicting_replies`: yet clients receive `false` and then `true`.
- `correct_replies_agree`: the correct version satisfies reply agreement.

**Fix:** record outputs in the state, or check events over histories.

## 2. Agreement

### `Agreement.lean`: a fixed honest set cannot handle adaptive corruption

```
Agreement honest decision ρ := ∀ t u, ∀ i ∈ honest, ∀ j ∈ honest, ∀ x y,
  decision (ρ t) i = some x → decision (ρ u) j = some y → x = y
```

**For a fixed fault set the property is correct**, and it is cross-time. All
current uses fix the faulty nodes in advance. The gap is **adaptive corruption**,
which the repo models in `Protocol/AdaptiveThreat.lean`: a node decides while
honest and is corrupted later. Example: three nodes, node 0 corrupted at time 2.

- `decidedThenCorrupted`: node 0 decides `false` while honest; nodes 1 and 2
  decide `true`. A real disagreement, yet `Agreement {1, 2}` holds
  (`run1_static_passes`).
- `garbageAfterCorruption`: node 0 writes `false` only after corruption. No
  honest disagreement, yet any honest set containing node 0 rejects it
  (`run2_static_with_0_fails`).
- `no_static_honest`: no fixed honest set rejects the first run and accepts the
  second.

**Fix:** count only decisions made while honest, with honesty depending on time
(`AgreementWhileHonest honestAt`). It rejects the first run and accepts the
second. The adaptive safety notion `AdaptiveThreat.Request.Safety` cannot state
this either: its invariant sees only `w.state`, not `w.corrupted` or history.

As with finality, `decision` must read what nodes actually output. Validity and
termination are separate requirements: deciding nothing, or always the same
value, satisfies `Agreement`.

## 4. Finality and persistence

### `Finality.lean`: the property is fine; the risk is the predicate

```
Finality finalized ρ := ∀ t u, t ≤ u → ∀ k v, finalized (ρ t) k v → finalized (ρ u) k v
```

**The property looks correct.** It states persistence: once `finalized s k v`
holds, it holds at every later time. What it guarantees depends entirely on the
`finalized` predicate it is evaluated on. If that predicate is wrong, clearly
broken chains pass. Example: heights are keys, blocks are values.

- **Several values per key.** `finalized` is a relation, so it can hold for two
  blocks at one height. `conflict_final` holds, yet `conflict_two_blocks`:
  blocks A and B are both final at height 10.
- **Reading the wrong data.** `finalized` reads a bookkeeping log, not what
  clients are served. `reorg_final` holds, yet `reorg_serves_other`: the log
  keeps A while clients are served B.

**A correct `finalized` must:**

1. **Give one value per key.** Use a function,
   `finalized s k v := final s k = some v` with `final : S → Key → Option Value`.
   Then persistence means the block at height `k` never changes, and a conflict
   cannot even be written. Alternatively, keep the relation and add uniqueness at
   each instant; with `Finality` it gives uniqueness over time (`unique_over_time`).
2. **Read the state clients are served.** On the served chain, the reorg is
   rejected (`reorg_not_served_final`).

The case studies' own finality requirements (`QuorumCommit`, `CommitteeHandover`,
`SealedAuction`) already follow both rules: per-node `Option` decisions, or a
frozen state, read from the arena's actual step function.

## 7. Atomicity and transaction resolution

`Properties.Atomicity`, `TransactionResolution` and `ExclusiveResolution`
(`Dovetail/Properties/Trace.lean`) are checked one instant at a time. None says
a decision stays decided. The examples use two payments from Alice to Bob, each
with a status and an "applied" flag.

### `ExclusiveResolution.lean`: both outcomes allowed

It forbids commit and abort only *at the same instant*.

- `exclusive_always`: with one status per payment it holds for every trace.
- `retry`: payment 0 is aborted, the client retries, then payment 0 commits.
  `retry_exclusive` holds, yet `retry_both_outcomes` and `retry_pays_twice`.

**Fix:** `retry_not_exclusive_over_time`: exclusivity across the whole run
rejects it.

### `Atomicity.lean`: effects come and go

It relates effects and decisions *within each state*.

- `retry_atomic` holds, yet `retry_aborted_takes_effect`.
- `vanish_atomic` holds, yet `vanish_loses_effects` (committed, then gone).

**Fix:** require effects to persist after commit and never follow an abort.

### `TransactionResolution.lean`: one decision is enough

It needs one later instant at which the payment is committed or aborted.

- `vanish_resolves` holds, yet `vanish_unresolved_forever`.
- `abortAll_resolves` and `abortAll_stably_resolved` hold, yet
  `abortAll_never_pays`.

**Fix:** stable resolution (`EventuallyAlways`) rejects `vanish`
(`vanish_not_stably_resolved`). Nothing in the family rejects `abortAll`; that
needs a non-triviality requirement (e.g. all vote yes, no failure ⇒ commit).

### `TransientResolution.lean`: resolution is not finality

One transaction is pending, then committed with its effect, then aborted without
it. `all_three_but_reversal`: all three properties hold while the commit is
reversed. `atomicity_implies_exclusive`: given `Atomicity`, `ExclusiveResolution`
adds no constraint. The repository treats temporal finality as a separate
requirement; a contract that needs it must state it.

## 10. Dominant-strategy incentive compatibility

### `Dominant.lean`: the property is fine; the risk is the strategy space

```
Dominant i s := ∀ σ τ, payoff (change σ i τ) i ≤ payoff (change σ i s) i
```

`StrategicGame.Dominant` (`Dovetail/GameTheory.lean`) is correct weak dominance.
It only ranges over the strategies in the game's `Strategy` type, so deviations
left out of that type are never checked. Example: a first-price auction, which
is not truthful; bidders value the item at 10 and 6.

- Strategies "bid your value" or "abstain" only: truthful bidding is dominant
  (`restricted_truthful_dominant`).
- Every bid allowed: against a bid of 3, bidding 4 earns 6 and bidding the true
  value 10 earns 0 (`shading_beats_truth`), so truthful bidding is not dominant
  (`full_truthful_not_dominant`).
- Weak dominance does not single out truth-telling: in the restricted game,
  abstaining is dominant too (`restricted_abstain_dominant`).

**What a correct game must do:** its `Strategy` type must contain every deviation
a participant can make. The only production use, `Finance/Stablecoin/Run.lean`,
uses exit or wait, which is that model's whole action set.

**Duplicates:** the same idea is defined separately as `Sealed.Dominant`
(`Mechanisms/Sealed.lean`, used by the mechanism case studies; it explicitly
ranges over every report including abstention) and `MultiUnit.DSIC`
(`Mechanisms/MultiUnit/Model.lean`). No lemma links the three.

### `ExPostIC.lean`: ex-post IC is not dominant-strategy truthfulness

```
ExPostIC σ := ∀ θ i τ, payoff θ (update (atType σ θ) i τ) i ≤ payoff θ (atType σ θ) i
```

`BayesianGame.ExPostIC` (`Dovetail/GameTheory.lean`) is correct ex-post
incentive compatibility: truth is optimal **if everyone else also follows `σ`**.
`docs/DOVETAIL_AUDIT.md` lists it under dominant-strategy IC, but it is weaker.
Example: a mechanism paying a player 1 when its honesty matches the other
player's (both truthful or both lying), 0 otherwise.

- `truthful_ex_post`: the truthful policy is ex-post IC.
- `truthful_not_dominant`: if the other player lies, lying pays 1 and
  truth-telling pays 0.

**Risk:** citing `ExPostIC` as a dominant-strategy guarantee. It is not used in
production. The strategy-space risk above applies to it as well.

## 11. Nash and epsilon-Nash incentive compatibility

### `Nash.lean`: the definitions are fine; their inputs decide what they mean

`StrategicGame.Nash` and `EpsilonNash` (`Dovetail/GameTheory.lean`) are the
standard definitions; the strategy-space risk of code 10 applies to them too.

- **`FullImplementation equilibrium good`** takes `equilibrium` as an arbitrary
  predicate, not `Nash`. In a coordination game with a good equilibrium (both A)
  and a bad one (both B), full implementation fails for `Nash`
  (`not_fully_implemented`) but holds once the "equilibrium" predicate already
  includes `good` (`rigged_full_implementation`). A meaningful claim must pass a
  real solution concept such as `Nash`.
- **`OperationalContext.RobustNash`** measures payoffs at the context's fixed
  `horizon`. With horizon 0 every profile is 0-Nash (`robustNash_horizon_zero`):
  nothing has happened yet. More generally, a deviation whose effect appears
  after the horizon is never seen. The horizon must cover settlement; the sealed
  mechanism's horizon (2) matches its admission → settlement → closed rounds.

**Usage:** `RobustNash` is used through `Model.ViewIncentive` (the sealed auction's
`incentives/current-view-Nash`). It checks view-based deviations only; deviations
with private memory are `MemoryNash` / `Model.Incentive`, as the repo documents.
`FullImplementation`, `WeakImplementation`, `Nash` and `EpsilonNash` are not used
by any certificate directly.

## 12. Coalition resistance

### `Coalition.lean`: `CoalitionModel` is not tied to the game

`StrongNash`, `ParetoCoalitionResistant` and `TransferableCoalitionResistant`
(`Dovetail/GameTheory.lean`) are the standard notions over the game's product
deviations. `CoalitionModel` takes its `Deviation` type and `payoff` as free
inputs: nothing requires the deviations to include what a coalition can actually
do, or the payoffs to agree with the game. Its docstring says the payoff "must be
instantiated from their actual execution law"; the type does not enforce it.

Example: the prisoner's dilemma, recommending that both defect.

- `allDefect_not_strong`: cooperating together strictly gains, so it is not
  `StrongNash`.
- `rigged_no_member_gain`: with an empty deviation space, the strongest coalition
  property `NoMemberGain` holds, and with it `NoParetoGain` and `Transferable`.
- `product_detects`: a model whose deviations are the coalition's product
  strategies, paid by the game, rejects it.

**By design, not a flaw:** `side_payment_gap` shows a profile that is `StrongNash`
and Pareto-resistant, yet the pair gains 6 instead of 4 in total; with a side
payment both members gain. Only the transferable notion catches it, so a claim
must pick the notion matching whether transfers are possible.

**Usage:** `Examples/Assurance.lean` uses `TransferableCoalitionResistant` and a
`CoalitionModel` whose deviations are every distribution over outcomes, a sound
over-approximation. `Mechanisms/CoalitionResistance.lean` does not use
`CoalitionModel`; it defines its own Pareto notion over actual private-memory
coalition executions.

## 13. Individual rationality and participation

### `Participation.lean`: the outside option is an input, not an outside

Every IR predicate compares a payoff with an outside option supplied by the
caller or hardcoded to `0`. Nothing ties it to an available abstention or to the
value of an alternative opportunity.

- **`StrategicGame.IndividuallyRational outside`** (`Dovetail/GameTheory.lean`)
  accepts any `outside`. `ir_of_own_payoff`: with the profile's own payoffs as
  outside option, every profile of every game is IR. `ir_payoff_invariant`: IR
  only sees payoffs, so it cannot tell apart profiles where they coincide.
- **Opportunity cost is inexpressible.** A real outside option is often the
  value of the best alternative use of money, time or capacity, which can depend
  on what the others do. `outside : Player → ℝ` is a constant. In `joinGame`,
  joining pays 1 and the alternative pays 2 exactly when the other player joins.
  `no_constant_outside`: no constant outside option makes IR mean "joining beats
  the alternative" at every profile. `OperationalContext.outside` has the same
  limit (it depends only on the player's own type).
- **`Sealed.IndividuallyRational`** (`Dovetail/Mechanisms/Sealed.lean`) compares
  with a literal `0`. Abstention decodes to a `none` report, which the mechanism
  still settles (`sealed_abstain_is_missing_report`). A mechanism that pays
  abstainers 1 satisfies it (`sealed_ir`), yet abstaining strictly wins
  (`sealed_abstaining_better`).

**Not a flaw:** the bridge lemmas `nash_ir` and `bayesian_ic_ir` do require an
`abstain` profile achieving the outside option, as the audit doc says.

**Usage:** `OperationalContext.outside` is set to `fun _ _ => 0` in every instance
and read by no definition. The sealed auction's
`participation/ex-post-individual-rationality` compares with a literal `0`. The
use-case `participation/ex-post-IR` requirements use `Sealed.IndividuallyRational`;
mechanisms that also prove `Sealed.Dominant` (which quantifies over the `none`
report, e.g. PublicProject) are still protected against in-mechanism abstention.
Even `none` is not a true outside: the player set is fixed and an abstainer is
still settled (a PublicProject abstainer enjoys a project the others fund).


## Remote integration — 2026-11-15

All 13 Lean witness files at `origin/angelo-audit` (`bd8afd470`) were compared
byte for byte with the archives here and in `../angelo-audit-8d84bc9/`; every
file is identical. The complete upstream explanation is retained verbatim in
[UPSTREAM_README.md](UPSTREAM_README.md), whose paths and API names describe
that historical tree. The maintained production repairs and regressions are
preserved separately; archived witnesses are excluded from production imports,
certificate inputs and proof counts.
