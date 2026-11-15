# Dovetail: an illustrated guide

Open the [40-page PDF](../presentations/dovetail-illustrated-guide.pdf).

The guide follows the example-first approach, typography, and teal palette of
[Dovetail by example](../presentations/dovetail-mathematical-reference.pdf).
It starts with a repeated payment and develops the model, DSL, proof method,
larger applications, and a compact reference. It assumes programming and
state-machine familiarity, with no Lean background.

## Reading paths

| Pages | Contents |
| --- | --- |
| 1–7 | Introduction; guarded transfers; request/reply sequence; conservation; delayed replay |
| 8–14 | Typed client trees; probability; arena rounds; private memory; fairness; concurrency; refinement |
| 15–21 | Safety and progress; authentication; agreement; privacy; incentives; coalitions; resources and evidence |
| 22–27 | Bundle auction; shared infrastructure; private selection; reliable broadcast; public budgeting; further domains |
| 28–32 | Model/platform boundary; all ten assumption and ten primitive reference entries |
| 33–34 | Authoring, manifests, certificate review, and checking commands |
| 35–40 | All twenty property entries; notation; DSL APIs; proof patterns; linked source map |

The clickable contents and PDF bookmarks support navigation. Diagrams include
state transitions, sequence and probability trees, proof dependencies, quorum
intersections, time traces, task graphs, and exact numerical comparisons.
Everything is native vector content with selectable text and embedded fonts;
there are no raster illustrations, external Typst packages, or network assets.

## Scope and sources

The guide is grounded in source snapshot
`ff6631dfc86b6133f0501b2ef39fb31c9b4c257b`, dated 2026-09-29. Source links in the
PDF are pinned to that snapshot. The P01–P20, A01–A10, and R01–R10 IDs retain the
mathematical guide's reference scheme. The illustrated guide condenses the
longer guide's comparisons; it does not replace its detailed alternative designs.

The payment code snippet is imported directly from
[RetryPayment.lean](examples/RetryPayment.lean). Captions and scope notes distinguish
illustrative arithmetic and motivating network behavior from checked theorem
statements. In particular, the payment tutorial has no network/crash transition,
fairness does not supply a fixed deadline, unilateral truthfulness is distinct
from coalition resistance, and privacy protects the stated observation.
The guide introduces no production Lean modules, theorem counts, or certificates.
Unverified experiments are not presented as established results.

The [current validation record](../VALIDATION.md),
[protocol catalog](reference/PROTOCOL_CATALOG.md), and
[readiness assessment](audits/READINESS.md) remain the sources for production status.

## Edit and reproduce

Editable sources:

- [Guide](../presentations/dovetail-illustrated-guide.typ)
- [Theme and vector drawing helpers](../presentations/illustrated-theme.typ)
- [Build/check script](../scripts/build_illustrated_guide.py)

Use Typst **0.15.1**, Python 3, Poppler (`pdfinfo`, `pdftotext`, `pdffonts`, and
`pdftoppm` for rendering), DejaVu Sans, and DejaVu Sans Mono. Typst supplies the
New Computer Modern mathematical fonts. The shared compiler/font detection is
described in the [presentation build guide](../presentations/README.md).

From the repository root:

```sh
python3 scripts/build_illustrated_guide.py
python3 scripts/build_illustrated_guide.py --check
python3 scripts/build_illustrated_guide.py --check --render /tmp/dovetail-illustrated
```

The build checks all cited repository paths, 40 A4 pages, text bounds, nonempty
pages, Unicode extraction, and font embedding. `--check` rebuilds into a temporary
directory and compares bytes without changing the saved PDF. Creation time and
document date are fixed; matching font versions are needed for identical bytes.
`--render` writes one PNG per page. These commands do not run Lean.

## Documentation validation, 2026-09-29

All 40 rendered pages were inspected, including diagram arrows, labels,
mathematical subscripts, probability bar lengths, reference tables, and margins.
The build and a byte-for-byte rebuild passed: 40 A4 pages, four embedded Unicode
font faces, safe text bounds, and 59 source-link targets present in both the local
repository and the pinned snapshot. Local Markdown links also passed.

The separate `python3 scripts/documentation.py --check` command reports a stale
source fingerprint in the existing `protocols/bitcoin-consensus.json` validation
report. None of this guide's changes affects the proof-input fingerprint. This
pre-existing catalog freshness failure was not treated as a passing check, and
the production validation reports were left unchanged.

This is a documentation and artifact validation record. Production proofs were
not rerun for this documentation-only addition; existing proof evidence is linked
above. Any later proof work on the shared host must use the process-tree limiter
and run one build/check at a time, as specified in
[development instructions](DEVELOPMENT.md#build-resource-limits).
