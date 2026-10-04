# Audit counterexamples

Standalone Lean files that check claims about Dovetail's definitions. They are
not part of the production `Dovetail` library, are not imported by
`Dovetail.lean`, and do not count toward certificates or proof totals.

Both files target `Verification.Model.Safety`
(`Dovetail/Protocol/Verification.lean`), which checks an invariant on
`History.current h`, the **latest state only**. Each shows something that check
cannot see:

| File | Blind spot | Shows |
|---|---|---|
| `SnapshotSafety.lean` | the **order** of states | "never rolls back" cannot be expressed |
| `InvisibleOutputs.lean` | emitted **events** (outputs) | a service with conflicting replies passes as safe |

Run each with the resource limiter (see `AGENTS.md`), after `lake build`:

```sh
python3 scripts/resource_limited_run.py -- lake env lean -j1 audit/SnapshotSafety.lean
python3 scripts/resource_limited_run.py -- lake env lean -j1 audit/InvisibleOutputs.lean
```

All listed theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## `SnapshotSafety.lean`: order is invisible

`Model.Safety` depends only on the *set* of reachable states.

- `counter 0 1` (runs 0, 1, 1, …) and `counter 1 0` (runs 1, 0, 0, …) reach the
  same states `{0, 1}`, so every invariant gives them the same verdict
  (`same_snapshot_verdict`). The first never rolls back, the second does.
- `no_snapshot_invariant`: no `I : ℕ → Prop` makes `Model.Safety I` mean
  "no rollback" for all counters.
- `certificate_not_no_rollback`: a certificate labelled `safety/no-rollback`
  (actually proving `state ≤ 1`) passes for `counter 1 0`, which rolls back.
  The label is false, not the checked statement.

**Fix:** store the previous value in the state. `logged_expresses`: with state
`(prev, cur)`, the single invariant `prev ≤ cur` captures no rollback. This changes
the model; checking whole histories (`HistSafety`) does not.

## `InvisibleOutputs.lean`: outputs are invisible

Two replicas share a commit slot (first commit wins); a scheduler picks which one
serves each client. `buggy` replies with its own proposal instead of the committed
value. Its states are identical to the correct version; only replies differ.

- `buggy_safe`: replica states always agree (`Model.Safety Agreement`).
- `buggy_cross_time`: states agree across whole histories too, the safeguard the
  repo's use cases add against the snapshot problem.
- `buggy_conflicting_replies`: yet clients receive `false` and then `true`.
- `correct_replies_agree`: the correct version satisfies reply agreement.

**Fix:** record outputs in the state, or check events over whole histories
(`HistSafety` with `eventsOf`).
