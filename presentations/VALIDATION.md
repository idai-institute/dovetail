# Documentation and presentation validation

The visual review below was performed on **2026-09-21** using Lean 4.19.0,
Typst 0.15.1 and DejaVu 2.37. PDF byte-for-byte reproduction, layout bounds,
documentation freshness and local links were rechecked on **2026-09-22**. Both
teaching examples also pass in the current full repository workflow.

On **2026-11-11** all three PDFs were rebuilt with the same Typst 0.15.1, DejaVu 2.37
and creation timestamps after the repository moved its demos to `demos/` and grouped
`docs/` into subfolders. Before editing, rebuilding the unchanged sources gave
pixel-identical pages except introduction slide 9, which now shows the
`abbrev api` declaration from the Lean 4.34.1 port of `RetryPayment.lean`.
The only other changes are the updated source paths; page counts are unchanged
and the introduction passes the layout-bounds check.

## Scope and proof baseline

The deck was authored against commit `900b58d` on 2026-09-21. That historical
snapshot is not the current production baseline. See the repository's
[validation record](../VALIDATION.md) for current module, manifest and audit counts.
The documentation generator checks current report and manifest fingerprints.

Both teaching examples are outside the production umbrella and have separate
Lean checks in the full validator. The original [quota tutorial](../docs/examples/Quota.lean) remains
unchanged. The revised deck uses [RetryPayment.lean](../docs/examples/RetryPayment.lean),
whose complete source was elaborated successfully after the definitions and
proofs were written. Its printed dependency results are:

| Theorem | Logical dependencies |
| --- | --- |
| `retry_balances` | `propext`, `Classical.choice`, `Quot.sound` |
| `every_client_conserves` | `propext`, `Classical.choice`, `Quot.sound` |
| `run_conserves` | `propext`, `Classical.choice`, `Quot.sound` |
| `transfer_idempotent` | `propext`, `Quot.sound` |
| `delayed_replay_ignored` | `propext`, `Classical.choice`, `Quot.sound` |

These dependency closures cover the operation-preservation and recorded-key
preservation lemmas used by the displayed/top-level results. No unfinished proof
or additional logical axiom supplies conservation or duplicate suppression.

## Recorded checks at authoring

| Check | Result |
| --- | --- |
| `python3 scripts/documentation.py --check` | Both generated indexes current; all report fingerprints and manifest identities match |
| `lake env lean docs/examples/Quota.lean` | Pass; both printed dependency lists contain only allowed standard axioms |
| `lake env lean docs/examples/RetryPayment.lean` | Pass; all five printed dependency lists contain only allowed standard axioms |
| `python3 scripts/build_presentation.py --check` | Rebuilt PDF matches the tracked artifact byte for byte |
| PDF layout checks | 29 nonempty pages, each 960 × 540 points; extracted text within safe page bounds |
| PDF fonts | All four used font faces embedded, with Unicode mappings |
| Local Markdown file links | All targets in the root README, documentation and presentation guides exist |
| `git diff --check` | Pass; PDF declared binary in `.gitattributes` |
| `sha256sum -c source-manifest.sha256` | Refreshed snapshot checksums pass |

Rendered all slides from the actual PDF, inspected the contact sheets, and
reviewed full-size code and equation slides for readability, clipping and
mathematical notation. The revised review checked subscripts, primes, set notation,
fractions, probability notation and code readability. The full conservation proof
and its helper lemmas are imported directly from the checked Lean file, without
omitted cases. The mathematical transition, conservation predicate, run corollary
and replay statements were compared with their Lean definitions. Scope notes
distinguish atomic ledger semantics from authentication, crash recovery and network
progress. The existing protocol survey retains the valid-input condition for
broadcast liveness, nonnegative values for allocation IR, the DP observer, and
fixed-type versus ex-ante coalition distinctions.

## Reproduce

```sh
python3 scripts/documentation.py --check
python3 scripts/resource_limited_run.py -- lake env lean docs/examples/Quota.lean
python3 scripts/resource_limited_run.py -- lake env lean docs/examples/RetryPayment.lean
python3 scripts/build_presentation.py --check --render /tmp/dovetail-slides
sha256sum -c source-manifest.sha256
```

The inexpensive documentation checks supplement the production proof workflow.
They do not infer semantic correctness from a requirement name, PDF rendering,
or the existence of a source link. The [speaker notes](NOTES.md) link the concrete
theorems and explain what each slide summarizes.
