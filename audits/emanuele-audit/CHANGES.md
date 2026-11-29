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

## Fix 3: confidentiality scope documented (documentation and docstrings only)

**Property.** #8 Confidentiality and perfect/statistical privacy.

**Issue.** The definitions and existing proofs are correct, but the text
overstated what is implemented.

- `Model.Confidentiality`, `Model.ConfidentialUntil` and
  `Arena.ActiveConfidentiality` compare, at each time, the coalition's current
  view and its retained memory. Memory changes only on rounds where `active`
  holds, so with inactive rounds two views that are each uniform can together
  reveal the secret. This is finding A1 in
  [`PROPERTY_SEMANTICS_RECHECK_2026-10-12.md`](../PROPERTY_SEMANTICS_RECHECK_2026-10-12.md)
  and A5 in [`PROPERTY_REVIEW_2026-10-12.md`](../PROPERTY_REVIEW_2026-10-12.md).
  The full-transcript API that it recommended
  (`ThreatContext.BoundedConfidentiality`, `AllTimeConfidentiality`) was added,
  but the old adapters were neither changed nor marked, and no protocol proves
  the new API.
- Every existing certificate uses `active := fun _ => true`, so none is affected:
  the sealed auction proves `ConfidentialUntil 3` and the sealed mechanisms prove
  `ConfidentialUntil 2`, for every coalition, with one fixed environment.
- `StatisticalPrivacy` is not used anywhere: there is no operational statistical
  adapter and no protocol result, although the property's meaning mentions laws
  "within a stated statistical distance".
- The environment set of every proof is a single service, and the environment's
  own observations are not part of the compared view.

**Change.** No proof or definition changed. Two Lean files gained docstring
text only.

| File | Change |
| --- | --- |
| `docs/audits/DOVETAIL_AUDIT.md` | Section 8: added a paragraph on the snapshot comparison and `active`, the full-transcript API, what is actually proved, and the missing statistical result. The existing text is unchanged. |
| `docs/theory/RANKED_PROPERTIES_PROOFS_PRIMITIVES.md` | Same paragraph. |
| `library/entries/properties/confidentiality-and-perfect-statistical-privacy.json` | Same paragraph in `meaning`. The `lean` references are unchanged. |
| `docs/LIBRARY.md` | Regenerated with `python3 scripts/library.py`. `tests/LibraryReferences.lean` is byte-identical. |
| `Dovetail/Protocol/Verification.lean` | New docstring on `Model.Confidentiality`; one sentence added to the `Model.ConfidentialUntil` docstring. |
| `Dovetail/Controllers.lean` | Two sentences added to the `ActiveConfidentiality` docstring. |
| `source-manifest.sha256` | Regenerated. |
| `audits/emanuele-audit/CHANGES.md` | This entry. |

**Not done (future work, separate pull request).** Re-prove the auction and
sealed-mechanism privacy against `ThreatContext.BoundedConfidentiality`, then
deprecate the snapshot adapters or make them quantify over `active`.

**Validation.**

- Review: the Lean diff adds only text inside `/-- ... -/` docstrings, so
  elaboration and proofs are unaffected; no docstring contains `-/`. Every link
  target and named declaration exists. No other file copies these docstrings.
- Non-Lean checks, all passing: `scripts/source_manifest.py --check`,
  `scripts/library.py --check`, `tests/test_library.py`,
  `tests/test_source_manifest.py` and `tests/test_source_fingerprint.py`.
- Lean compilation is left to CI, which is currently blocked by the runner's
  disk space (see the pull request).

**Commit.** `Document confidentiality snapshot scope` on `emanuele-audit`.

## Local Lean verification of fixes 1–3

Fixes 1 and 3 above say Lean compilation was left to CI. Core CI on the pull
request could not run, because the GitHub runner ran out of disk space during
Lean setup. The same thing happens on `main`. The commits were therefore
compiled locally on 2026-11-24 at `4165196`, which contains all three fixes:

- Toolchain: Lean 4.34.1 (from `lean-toolchain`), with the Mathlib and Duper
  revisions pinned in `lakefile.lean`. Mathlib came from the prebuilt cache
  (`lake exe cache get`).
- Every command ran under `python3 scripts/resource_limited_run.py`, which
  limits it to 2 GiB of memory, no swap, 200% CPU and one Lean thread, as
  required by `AGENTS.md`. The commands ran one at a time.

| Command | Result |
| --- | --- |
| `lake build` | Full library, 325 modules (3403 jobs): completed with no errors in about 24 minutes. No file changed by fixes 1–3 produced a warning or an error. |
| `lake env lean -t0 -j1 Audit.lean` | Passed. Compared with the committed `review/audit-output.txt`, the only difference is the safe-declaration count, 15948 → 15949. The extra declaration is the new `termination_iff_irreversibleCompletion`, which depends on no axioms. No theorem depends on `sorryAx` or on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. |
| `lake env lean tests/GDocFollowupRegressions.lean` | Passed with no messages. This file contains fix 1's new regressions. |

Not run locally: the full `scripts/validate.py`, which rewrites the `review/*`
evidence files, and the other regression files. `review/audit-output.txt` is
generated evidence, is excluded from `source-manifest.sha256`, and is left for
the validation workflow to regenerate.
