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

## Fix 2: atomicity documentation no longer overclaims (documentation only)

**Property.** #7 Atomicity and transaction resolution.

**Issue.** The documentation presented `Properties.Atomicity`,
`TransactionResolution` and `ExclusiveResolution` as the property and said
"this family is used when reasoning about escrow, settlement, two-phase commit,
durable auctions, and payments". Two problems:

- The three predicates are checked one state at a time. On their own they accept
  a reversed decision, abort followed by commit, and abort-all. These are Angelo's
  counterexamples in
  `audits/evidence/angelo-audit-8d84bc9/07-atomicity-transaction-resolution/`.
  The complete contracts that reject them already exist in
  `Dovetail/Properties/Transactions.lean`: `GlobalAtomicTransaction` and
  `DistributedAtomicCommitment`.
- No protocol in the repository instantiates any of these definitions. A search
  of `Dovetail/`, `protocols/`, `rust/`, `scripts/` and the library templates
  finds them only in their defining files. `Examples/TwoPC.lean` proves only the
  one-state predicate `commitSafe`.

**Rejected alternatives.** These were reviewed in
[`META_AUDIT_2026-10-12.md`](../META_AUDIT_2026-10-12.md) and checked in
[`SecondOrderAuditChecks.lean`](../SecondOrderAuditChecks.lean):

- Replacing `Atomicity` with the compact formula: it is equivalent
  (`atomicity_compact_iff` in `audits/MetaAuditChecks.lean`), so it adds no
  guarantee, and it would break existing proofs that use positional projections.
- `AtomicSafety + CommitCompletion`: it admits staged visibility
  (`proposed_contract_allows_staged_visibility`), so it is weaker than atomic
  visibility.
- `JustifiedAbort`: with an unconstrained reason it accepts every abort
  (`trivial_reason_justifies_every_abort`).

**Change.** No Lean file changed.

| File | Change |
| --- | --- |
| `docs/audits/DOVETAIL_AUDIT.md` | Section 7: replaced the usage sentence with a paragraph saying the predicates are one-state building blocks, naming the complete contracts, and stating that no protocol instantiates them yet. |
| `docs/theory/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md` | Same paragraph, which was a copy of the same text. |
| `library/entries/properties/atomicity-and-transaction-resolution.json` | Same paragraph in `meaning`. The `lean` references are unchanged. |
| `docs/LIBRARY.md` | Regenerated with `python3 scripts/library.py`. `tests/LibraryReferences.lean`, generated by the same script, is byte-identical. |
| `source-manifest.sha256` | Regenerated. |
| `audits/emanuele-audit/CHANGES.md` | This entry. |

**Validation.**

- Review: every link target and every named declaration exists; the
  "not instantiated" claim was checked by searching the whole repository; the
  diff touches only the intended paragraph.
- Non-Lean checks, all passing: `scripts/source_manifest.py --check`,
  `scripts/library.py --check`, `tests/test_library.py`,
  `tests/test_source_manifest.py` and `tests/test_source_fingerprint.py`.
- No Lean build is needed, because no Lean file changed. The website build
  (`mkdocs --strict`, which includes `docs/`) is left to the docs CI workflow.

**Commit.** `Document atomicity predicates as building blocks` on
`emanuele-audit`.
