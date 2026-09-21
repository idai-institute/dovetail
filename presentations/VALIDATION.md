# Documentation and presentation validation

Checked on **2026-09-21** using Lean 4.19.0, Typst 0.15.1 and DejaVu 2.37.

## Scope and proof baseline

This documentation task adds no production Lean modules or changes to the
original formalization. The production baseline remains commit `900b58d`:
197 modules, 21 manifests, 302 named requirements and 7,850 audited safe
declarations. The full prior validation and independent kernel audit are recorded
in [VALIDATION.md](../VALIDATION.md). They were not rerun for documentation changes.

The current production Lean input fingerprint still matches all recorded
certificate reports:

```text
df632c8ee135326a6bd667cd5600c7b5a0ad7db5ac47ebe02ab9c8774e978073
```

Both teaching examples are outside the production umbrella and have separate
Lean checks. The original [quota tutorial](../docs/examples/Quota.lean) remains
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

## Checks performed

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
lake env lean docs/examples/Quota.lean
lake env lean docs/examples/RetryPayment.lean
python3 scripts/build_presentation.py --check --render /tmp/dovetail-slides
sha256sum -c source-manifest.sha256
```

The inexpensive documentation checks supplement the production proof workflow.
They do not infer semantic correctness from a requirement name, PDF rendering,
or the existence of a source link. The [speaker notes](NOTES.md) link the concrete
theorems and explain what each slide summarizes.
