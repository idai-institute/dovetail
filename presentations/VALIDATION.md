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

The new [quota tutorial](../docs/examples/Quota.lean) was elaborated separately.
Its exact-client-result and universal-quota-bound proofs have only the standard
dependencies `propext`, `Classical.choice` and `Quot.sound`; no unfinished proof
or extra logical axiom appears in their printed dependencies. Exhausted-quota
rejection is proved by reflexivity in the same file.

## Checks performed

| Check | Result |
| --- | --- |
| `python3 scripts/documentation.py --check` | Both generated indexes current; all report fingerprints and manifest identities match |
| `lake env lean docs/examples/Quota.lean` | Pass; both printed dependency lists contain only allowed standard axioms |
| `python3 scripts/build_presentation.py --check` | Rebuilt PDF matches the tracked artifact byte for byte |
| PDF layout checks | 29 nonempty pages, each 960 × 540 points; extracted text within safe page bounds |
| PDF fonts | All four used font faces embedded, with Unicode mappings |
| Local Markdown file links | All targets in the root README, documentation and presentation guides exist |
| `git diff --check` | Pass; PDF declared binary in `.gitattributes` |
| `sha256sum -c source-manifest.sha256` | Refreshed snapshot checksums pass |

Rendered all slides from the actual PDF, inspected the contact sheets, and
reviewed full-size code and equation slides for readability, clipping and
mathematical notation. The final review checked subscripts, primes, denominator
grouping, source references and assumptions, including valid input for broadcast
liveness, nonnegative values for allocation IR, the DP observer, and fixed-type
versus ex-ante coalition claims.

## Reproduce

```sh
python3 scripts/documentation.py --check
lake env lean docs/examples/Quota.lean
python3 scripts/build_presentation.py --check --render /tmp/dovetail-slides
sha256sum -c source-manifest.sha256
```

The inexpensive documentation checks supplement the production proof workflow.
They do not infer semantic correctness from a requirement name, PDF rendering,
or the existence of a source link. The [speaker notes](NOTES.md) link the concrete
theorems and explain what each slide summarizes.
