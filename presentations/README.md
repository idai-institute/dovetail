# Dovetail technical introduction

For an example-led introduction and visual reference, open the
[40-page illustrated guide](dovetail-illustrated-guide.pdf). It follows the style
of [Dovetail by example](dovetail-mathematical-reference.pdf), with native vector
diagrams, worked studies, and the full property/assumption/primitive reference IDs.
See its [source, scope, and validation record](../docs/ILLUSTRATED_GUIDE.md).
Build it with `python3 scripts/build_illustrated_guide.py`; use `--check` for a
reproducible rebuild and `--render DIR` to render all pages. This does not run Lean.

For the Bitcoin-specific mathematical companion, see
[Bitcoin in Dovetail](bitcoin-mathematical-guide.pdf) and its
[scope, source, and build guide](../docs/bitcoin/BITCOIN_GUIDE.md).

Open [dovetail-introduction.pdf](dovetail-introduction.pdf).

The presentation targets technically literate protocol designers, assumes no
Lean expertise, and takes **25–30 minutes**. It has 28 main slides and one source
appendix. The [speaker notes](NOTES.md) give a timed route and clarify theorem
boundaries. Equations and diagrams are vector content; text is selectable and
fonts are embedded. The PDF includes section bookmarks.

See the [validation record](VALIDATION.md) for the documentation checks, proof
baseline and visual review.

## Contents

- Explicit notation for types, states, profiles, views, probability laws, support,
  `pure`, `map`, `bind` and finite arena execution.
- An end-to-end atomic transfer example: mathematical transition, typed DSL
  interface, service, retrying client and a concrete execution.
- Conservation expressed mathematically and as a Lean proposition, followed by
  the complete preservation and induction proofs and the initial-state corollary.
- Immediate and delayed duplicate-request properties, with checked Lean proofs.
- Trace, privacy and incentive definitions, then a short survey of broadcast,
  combinatorial allocation, private selection and shared infrastructure results.
- Certificate checking, model premises and the scope of each theorem.

The deck was authored against commit `900b58d` on 2026-09-21; current production
validation is recorded in [the repository validation record](../VALIDATION.md).
It summarizes existing results and does not introduce additional production
protocol claims. [RetryPayment.lean](../docs/examples/RetryPayment.lean) is a
teaching example checked by the full validator; the deck imports its definitions and complete
proofs directly. The [walkthrough](../docs/guides/RETRY_PAYMENT_WALKTHROUGH.md) gives the
same example in prose, mathematics and source references. The shorter
[quota tutorial](../docs/examples/Quota.lean) remains available in the repository.

## Build

Editable sources are [dovetail-introduction.typ](dovetail-introduction.typ) and
[theme.typ](theme.typ). No external Typst packages, web assets or remote services
are used at build time.

Required tools:

- [Typst 0.15.1](https://github.com/typst/typst/releases/tag/v0.15.1).
- Python 3, and Poppler's `pdfinfo`, `pdftotext`, `pdftoppm` utilities.
- DejaVu Sans and DejaVu Sans Mono fonts (Debian/Ubuntu: `fonts-dejavu-core`).
  Mathematical fonts are supplied by Typst's embedded New Computer Modern family.
- The repository's Lean dependencies, to recheck the tutorial.

From the repository root:

```sh
python3 scripts/documentation.py --check
python3 scripts/resource_limited_run.py -- lake env lean docs/examples/RetryPayment.lean
python3 scripts/build_presentation.py
python3 scripts/build_presentation.py --check
python3 scripts/build_presentation.py --render /tmp/dovetail-slides
```

The build script checks the pinned compiler, font availability, catalog freshness,
page count and text bounding boxes. `--check` rebuilds in a temporary directory
and compares PDF bytes. It does not silently update the tracked artifact.
`--render` creates one PNG per slide for visual inspection. The PDF's date and
creation timestamp are fixed; byte-for-byte reproduction also requires the same
fonts. The local build uses DejaVu 2.37. No Python imaging dependency is required
to build or validate the PDF.

On the current ARM64 workstation, the official Typst binary was installed at
`~/.local/bin/typst` after checking the release asset's SHA-256:
`5aa8d74a3d906e60ea12a66ac2f37f8eef1b14cbad7182a745e393a10c23dcee`.
This hash applies to `typst-aarch64-unknown-linux-musl.tar.xz`, not other platforms.

## Editing and review

Edit the `.typ` source, rebuild, then inspect the rendered slides. Additions that
change the number of slides require updating the expected count in the build
script and the timing notes. Keep mathematical notation readable at presentation
scale. Check subscripts, fractions and quantifier scopes in the rendered PDF;
successful typesetting alone does not establish mathematical fidelity.

The footer on each slide identifies its source definitions or theorems. The
[property reference](../docs/reference/PROPERTY_REFERENCE.md),
[module index](../docs/reference/MODULE_INDEX.md) and
[protocol catalog](../docs/reference/PROTOCOL_CATALOG.md) provide clickable source navigation.
For proof changes, follow the full [development validation](../docs/DEVELOPMENT.md).
