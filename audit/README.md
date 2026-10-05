# Audit counterexamples

Standalone Lean files that check claims about Dovetail's definitions. They are
not part of the production `Dovetail` library, are not imported by
`Dovetail.lean`, and do not count toward certificates or proof totals.

Folders follow the property numbering of
[`docs/DOVETAIL_AUDIT.md`](../docs/DOVETAIL_AUDIT.md). Every file shows a
definition that holds for a clearly broken system. Lean proves no false
proposition; what's false is the definition's natural reading.

| Code | File | Shows |
|---|---|---|
| 1 | `01-safety/SnapshotSafety.lean` | `Model.Safety` cannot see the **order** of states: "never rolls back" is inexpressible |
| 1 | `01-safety/InvisibleOutputs.lean` | `Model.Safety` cannot see **outputs**: conflicting client replies pass as safe |
| 7 | `07-atomicity-transaction-resolution/Atomicity.lean` | an aborted payment takes effect later; committed effects vanish |
| 7 | `07-atomicity-transaction-resolution/TransactionResolution.lean` | a payment resolved once stays unresolved forever; aborting everything counts |
| 7 | `07-atomicity-transaction-resolution/ExclusiveResolution.lean` | a payment is both aborted and committed; Alice pays twice |
| 7 | `07-atomicity-transaction-resolution/TransientResolution.lean` | all three hold while a commit is reversed |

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
