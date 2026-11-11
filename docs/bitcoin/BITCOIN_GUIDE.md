# Bitcoin in Dovetail: a mathematical guide

Read the [37-page PDF](../../presentations/bitcoin-mathematical-guide.pdf).
Its [editable Typst source](../../presentations/bitcoin-mathematical-guide.typ) uses
local fonts, vector equations, selectable text, clickable contents, and source links.

The guide introduces the Bitcoin development through its mathematical state and
DSL semantics, then explains twelve property families, six assumption topics,
and six primitive families. Each entry includes an example or comparison.
Assumptions and primitives discuss weaker alternatives and the guarantees lost
or retained. Proposed variants are distinguished from existing Lean theorems.

The four worked studies cover:

1. Following fees, burned outputs, and a coinbase reward through one block.
2. Mature conflicting spends and a higher-work reorganization.
3. An actual DSL client, the concrete byte-service supply theorem, and Lean proofs
   imported directly from the checked source.
4. Why observed confirmations do not reveal an attacker's actual private deficit.

The central distinction is between local validation guarantees and network
settlement guarantees. The guide states the exact supply bound, wire refinement,
Script and arithmetic results, and finite/infinite mining-race bounds. It also
defines prospective common-prefix, growth, quality, and merchant-settlement
targets without presenting them as completed proofs.

## Scope and source baseline

The later [Bitcoin proof increment](../../review/bitcoin-proof-validation.md) raises
the certificate to 65 requirements. The subsequent [connected mining increment](BITCOIN_MINING.md)
brings it to 70. The PDF retains the baseline below.

The proof baseline is Dovetail commit `d5ff077`. The Bitcoin certificate contains
59 named requirements; the twelve property families group existing requirements
and related lemmas, rather than adding new protocol claims. Only two assumption
packages are implemented: node-evaluator realization and isolated-race-law
conformance. The six assumption topics also explain conditions built into model
definitions and obligations for security results that remain open.

The implementation reference is Bitcoin Core v30.0, commit
`d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`. The guide is about this repository's
formalization. It does not claim verified Bitcoin Core, complete historical
acceptance, signature unforgeability, or a network settlement theorem.

For ongoing implementation details, use [Bitcoin consensus](BITCOIN.md), the
[rule and proof audit](BITCOIN_AUDIT.md), and
[open obligations](BITCOIN_OPEN_OBLIGATIONS.md). The PDF ends with a source map
and primary Bitcoin references. Baseline proof and fixture evidence is recorded
in [VALIDATION.md](../../VALIDATION.md).

## Build and review

Use the same Typst **0.15.1**, DejaVu fonts, and Poppler utilities as the
[technical introduction](../../presentations/README.md#build). No external Typst
packages or remote assets are fetched. From the repository root:

```sh
python3 scripts/build_bitcoin_guide.py
python3 scripts/build_bitcoin_guide.py --check
python3 scripts/build_bitcoin_guide.py --render /tmp/dovetail-bitcoin-guide
python3 scripts/documentation.py --check
```

The builder checks the compiler/fonts, 37 A4 pages, text bounds, and selectable
text. `--check` compares a temporary rebuild byte for byte with the tracked PDF.
Dates and timestamps are fixed; the same compiler and fonts are needed for exact
reproduction. `--render` produces PNGs for visual review. These documentation
commands do not invoke Lean.

To check the existing Bitcoin certificate, use the resource limiter and run one
proof command at a time:

```sh
python3 scripts/resource_limited_run.py -- \
  python3 scripts/dovetail.py check protocols/bitcoin-consensus.json --model-only

python3 scripts/resource_limited_run.py -- \
  python3 scripts/dovetail.py check protocols/bitcoin-consensus.json \
  --strict-assumptions --claim deployment/conditional-catchup-bound \
  --allow-package isolated-minority-mining-model
```

The document introduces no new Lean sources. The DSL and proof excerpts are read
directly from production files during typesetting; surrounding mathematical
exposition still requires semantic review. When changing a source theorem or its
scope, update the guide and its baseline explicitly instead of treating a
successful PDF build as a proof audit.

## Documentation validation, 23 September 2026

- The new PDF rebuilt byte for byte: 37 A4 pages, selectable text within safe
  bounds, and all four used font variants embedded.
- All page layouts were rendered and inspected; equations, contents, and Lean
  excerpts received detailed review. The excerpts come directly from the existing
  production proofs, and the claims were compared with their source statements.
- Generated module/protocol catalogs and local documentation links passed their
  checks. The existing 29-slide introduction also reproduced byte for byte.
- No Lean definitions, certificates, or manifests changed. Proof and fixture
  evidence remains the recorded `d5ff077` baseline; the full proof suite was not
  rerun for these documentation changes.
