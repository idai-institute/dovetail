# Emanuele audit: change log

Fixes made on branch `emanuele-audit`, one commit per fix. Each entry records
the issue, the files and declarations touched, the reasoning, and how the fix
was validated. Dated `audits/*` records are left unchanged.

## Fix 1: `Termination` no longer means only "reached once"

**Property.** #3 Liveness, termination and response.

**Issue.** `Properties.Termination done` was `Eventually done`: `done` holds at
one or more times. The name suggests "reaches `done` and stays there", but
nothing required `done` to persist, so a trace could reach `done` and then
leave it. The issue was raised in the Google Doc audit
([`02-audit.md`](../google-doc-audits-2026-10-12/02-audit.md)). The review in
[`META_AUDIT_2026-10-12.md`](../META_AUDIT_2026-10-12.md) (sections "Proposed
temporal fixes" and the Google "Audit" tab table) agreed to separate termination
from persistence and added `IrreversibleCompletion`, but left `Termination`
unchanged.

**Rejected alternative.** `Termination done := EventuallyAlways done` (the
original proposal) still accepts a trace that is done at time 0, not done at
time 1 and done forever from time 2. The repository already proves this
(`eventual_stability_allows_revocation` in `tests/GDocFollowupRegressions.lean`
and `eventual_stability_allows_earlier_reversal` in
`audits/MetaAuditChecks.lean`).

**Change.**

| File | Change |
| --- | --- |
| `Dovetail/Properties/Trace.lean` | `Termination done` is now `Eventually done ∧ Persistent done`, with a docstring. Added `termination_iff_irreversibleCompletion` (proved by `Iff.rfl`) so the two names cannot drift apart. `Liveness` is unchanged. |
| `tests/GDocFollowupRegressions.lean` | Added `termination_rejects_revocation` (the revoked trace is not `Termination`) and a positive `Termination` example. |
| `docs/reference/PROPERTY_REFERENCE.md` | Split the `Liveness` / `Termination` table row, which stated the old formula, and named the equivalence in the `IrreversibleCompletion` paragraph. |
| `source-manifest.sha256` | Regenerated with `python3 scripts/source_manifest.py --write`, as CI requires for any tracked-file change. |
| `audits/emanuele-audit/CHANGES.md` | This log. |

**Impact on other code.** No Lean declaration outside `Trace.lean` and this
regression file references `Termination`. The new definition is strictly stronger
than the old one, so no existing proof depended on the weaker meaning. Text that
lists `Termination Q` as a separate notion (`docs/audits/DOVETAIL_AUDIT.md`,
`docs/theory/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md` and the library entry
`liveness-termination-and-response.json`) remains accurate and is unchanged.

**Validation.**

- Local Lean build: not run. The required toolchain (v4.34.1) and dependencies
  are not installed on the development host. Lean compilation and the axiom audit
  are left to CI (`core.yml`) on the draft pull request.
- Independent review: the definition is well typed; `Iff.rfl` holds by
  unfolding; the new regressions use the same proof steps as the existing,
  passing `IrreversibleCompletion` regressions; no declaration name clashes;
  `Audit.lean` lists only selected theorems and needs no entry.
- Non-Lean checks, run before and after the change, all pass:
  `scripts/source_manifest.py --check`, `scripts/library.py --check`,
  `tests/test_library.py`, `tests/test_source_manifest.py` and
  `tests/test_source_fingerprint.py`.

**Commit.** `Redefine Termination as irreversible completion` on
`emanuele-audit`.
