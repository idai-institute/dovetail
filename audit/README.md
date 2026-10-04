# Audit counterexamples

Standalone Lean files that check claims about Dovetail's definitions. They are
not part of the production `Dovetail` library, are not imported by
`Dovetail.lean`, and do not count toward certificates or proof totals.

Run each file with the resource limiter (see `AGENTS.md`):

```sh
python3 scripts/resource_limited_run.py -- lake env lean -j1 audit/SnapshotSafety.lean
```

This needs the imported `Dovetail` modules to be built already (`lake build`).

## `SnapshotSafety.lean`

**Claim checked:** `Verification.Model.Safety`
(`Dovetail/Protocol/Verification.lean`) cannot express safety requirements that
depend on the order of states, such as "a value never rolls back" (Raft's Leader
Append-Only, monotone nonces, append-only logs).

**Why:** `Model.Safety I` checks `I (History.current h)` for every reachable
history `h`, so it depends only on the set of reachable states.

**Counterexample:** two deterministic one-counter models over state type `ℕ`:

| model | run | no rollback |
|---|---|---|
| `counter 0 1` | 0, 1, 1, … | holds |
| `counter 1 0` | 1, 0, 0, … | fails |

Both reach exactly `{0, 1}`, so every state invariant `I` gives them the same
`Model.Safety` verdict (`same_snapshot_verdict`). Hence no `I : ℕ → Prop`
satisfies `(counter a b).Safety I ↔ NoRollback a b` for all `a b`
(`no_snapshot_invariant`).

**False-but-certifiable claim:** `rollbackBundle` labels a genuine state-bound
requirement (`state ≤ 1`) as `safety/no-rollback`. Its `rollbackCertificate`
passes, while `counter 1 0` rolls back after one step (`certified_but_rollback`).
The theorem `certificate_not_no_rollback` proves that this certificate does
not imply the advertised claim. Lean does **not** prove the false proposition:
the mismatch is between the checked statement and its human-readable label.

**Scope and fix:** the limitation holds for a fixed state type. The second half
of the file rewrites the arena with a history variable: `logged a b` has state
`(prev, cur)`, and its step is the original step on `cur` plus recording the old
`cur` (`logged_step`). Then one invariant, `NoDrop (prev, cur) := prev ≤ cur`,
works for every `a b`:

- `logged_safety_iff`: `(logged a b).Safety NoDrop ↔ a ≤ b`
- `logged_expresses`: `∃ I, ∀ a b, (logged a b).Safety I ↔ NoRollback a b`,
  which is exactly what `no_snapshot_invariant` rules out for `counter`.

The proof goes through `Model.safety_of_invariant` with a strengthened inductive
invariant `Reach`, because `NoDrop` alone is not preserved by every step from an
arbitrary state. The cost is a different model, whose state type is `ℕ × ℕ`.

A history-level definition avoids changing the model. `HistSafety` in the file
has the same quantifiers as `Model.Safety` but checks `h` instead of
`History.current h`.

Checked: the file compiles, and `no_snapshot_invariant`, `logged_expresses`, and
`certificate_not_no_rollback` depend only on `propext`, `Classical.choice` and
`Quot.sound`.
