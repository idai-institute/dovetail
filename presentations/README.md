# Dovetail technical introduction

Open [dovetail-introduction.pdf](dovetail-introduction.pdf).

The presentation targets technically literate protocol designers, assumes no
Lean expertise, and takes **25–30 minutes**. It has 28 main slides and one source
appendix. The [speaker notes](NOTES.md) give a timed route and clarify theorem
boundaries. Equations and diagrams are vector content; text is selectable and
fonts are embedded. The PDF includes section bookmarks.

See the [validation record](VALIDATION.md) for the documentation checks, proof
baseline and visual review.

## Contents

- Observation-based probabilistic arenas, finite execution, private memory and
  pooled coalition attacks.
- Typed service/client programs, a checked quota example, linking, local
  processes, concurrency and asynchronous execution.
- Mathematical definitions of safety, agreement, liveness, fairness, privacy,
  individual incentives and three coalition-resistance notions.
- Verified broadcast, combinatorial allocation, private selection and shared
  infrastructure funding, including substantive assumptions and proved failures.
- Certificates, logical audits, assumption packages and repository navigation.

The proof baseline is commit `900b58d`, recorded on 2026-09-21. The presentation
uses the current Lean input fingerprint checked by the documentation generator.
It summarizes existing results and does not introduce additional production
protocol claims. [Quota.lean](../docs/examples/Quota.lean) is a new, separately
checked teaching example; the deck imports its code snippets directly.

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
lake env lean docs/examples/Quota.lean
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
[property reference](../docs/PROPERTY_REFERENCE.md),
[module index](../docs/MODULE_INDEX.md) and
[protocol catalog](../docs/PROTOCOL_CATALOG.md) provide clickable source navigation.
For proof changes, follow the full [development validation](../docs/DEVELOPMENT.md).
