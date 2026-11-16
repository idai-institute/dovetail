# Dovetail: protocol modeling and verification

Dovetail aims to turn required properties into a protocol through a loop in which
an agent proposes DSL code and proofs and Lean checks them. The implemented core
is a Lean library for defining protocols, observations and adversaries and proving
properties of their mathematical executions. An author or coding agent currently
supplies the design and proofs; the checker verifies the named claims and audits
their logical dependencies.

Start with the [documentation hub](docs/README.md), the
[checked tutorial](docs/guides/GETTING_STARTED.md), or the
[illustrated guide PDF](presentations/dovetail-illustrated-guide.pdf), which combines
an example-led introduction with diagrams and a property, assumption, and primitive
reference. The
[technical introduction PDF](presentations/dovetail-introduction.pdf) walks through
complete Lean proofs.
The [original formalization](docs/ORIGINAL_FORMALIZATION.md) is the design reference.
See [contributing](CONTRIBUTING.md) for the library workflow, semantic review
criteria and source-bound validation evidence.

The [Rust channel-machine prototype](rust/README.md) compiles an expressive async
Rust subset into executable nodes. Lean checks structured-source lowering, object
execution, global semantic-context preservation and explicit protocol claims.
A separate pinned Rust extraction proves native instruction interpretation;
source export, task scheduling, transport and code generation remain proof boundaries.
The [team guide](docs/RUST_CHANNEL_MACHINE.md) explains the machine state, adapter,
proof boundaries and source-to-runtime-to-Lean walkthrough with end-to-end tests.
The Rust reference records the supported subset and unfinished compiler obligations.
For an interactive auction with native Rust nodes and a replayable TCP trace, run
`python3 scripts/auction_web.py`; see the [web demo guide](rust/README.md#interactive-auction-demo).
For GitHub Pages, use the [frontend-only WebAssembly build](rust/README.md#frontend-only--github-pages).

## Build and check

The repository pins Lean **4.34.1**, mathlib and Duper through
`lean-toolchain`, `lakefile.lean` and `lake-manifest.json`.
Install [elan](https://github.com/leanprover/elan), Python 3 and Node.js, then
follow the [development setup](docs/DEVELOPMENT.md) to fetch dependencies.

On this shared Linux host, run proof commands through the checked-in limiter:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py
```

`--model-only` checks the mathematical certificate. Conditional deployment claims
require explicitly allowed assumptions or packages. To check a generated protocol
against a requester-owned specification, use
[`check-request`](docs/audits/VERIFICATION.md#requester-owned-specifications).

The limiter gives the process tree 2 GiB RAM, no swap, two cores' CPU quota and
one Lean worker. Run one build or check at a time. Other environments can run
the underlying commands directly; see [resource limits](docs/DEVELOPMENT.md#build-resource-limits).
The full validator also builds Duper, runs regressions and executable fixtures,
checks generated certificates and tutorials, and discovers every protocol manifest.

## Model and proof interfaces

- [Formalization](docs/reference/FORMALIZATION.md): states, private types, observations,
  probabilistic transitions, controller memory, finite and infinite executions.
- [DSL reference](docs/reference/DSL_REFERENCE.md): typed service programs, local processes,
  concurrency and asynchronous scheduling. Lean is the authoring language.
- [Property reference](docs/reference/PROPERTY_REFERENCE.md): precise safety, liveness,
  privacy, incentive and coalition definitions, with their quantifier scopes.
- [Protocol pipeline](docs/reference/PROTOCOL_PIPELINE.md): bundle a model, requirements,
  proofs and a manifest for checking.
- [Assumption packages](docs/reference/ASSUMPTIONS.md): group typed premises and check
  allow/ban policies for conditional claims.

Import `Dovetail` for the complete library. The generated
[module index](docs/reference/MODULE_INDEX.md) and [protocol catalog](docs/reference/PROTOCOL_CATALOG.md)
link production modules and every certified requirement.

## Examples and scope

| Development | What the guide covers |
| --- | --- |
| [Retrying transfer](docs/guides/RETRY_PAYMENT_WALKTHROUGH.md) | End-to-end mathematics, DSL and Lean proofs of conservation and duplicate suppression |
| [Sealed auction](docs/guides/AUCTION_PIPELINE.md) | Settlement, disclosure privacy, unilateral incentives and explicit collusion failures |
| [Reliable broadcast](docs/guides/RELIABLE_BROADCAST.md) | Asynchronous Byzantine agreement and integrity; progress under stated fairness premises |
| [Combinatorial allocation](docs/guides/COMBINATORIAL_AUCTION.md) | Executable optimization, bundle truthfulness, welfare and coalition failure |
| [Private selection](docs/guides/PRIVATE_SELECTION.md) | Accuracy and full-transcript differential privacy for adaptive clients with enforced budgets |
| [Shared infrastructure](docs/guides/SHARED_INFRASTRUCTURE.md) | Exact cost recovery and coalition resistance, with explicit transfer and insurance boundaries |
| [Fragment funding](docs/research/FRAGMENT_FUNDING.md) | Coalition resistance under alias fragmentation of fixed workloads; novelty unestablished |
| [Multi-unit auctions](docs/research/MULTI_UNIT_AUCTIONS.md) | Fixed-range lower bound and a tight baseline; unrestricted research target unresolved |
| [Public budgeting](docs/research/PARTICIPATORY_BUDGETING.md) | Exact FJR, bounded approval search, exhaustive allocation and replay-safe settlement; strategic manipulation is possible |
| [Bitcoin](docs/bitcoin/BITCOIN.md) | UTXO/supply safety, wire and Script execution, fork choice and a separate IID mining-race bound; network consensus incomplete |
| [Stablecoins](docs/guides/STABLECOINS.md) | Rational Terra run, reserve-backed redemption, conditional endogenous design and a sharp collateral minimum |
| [Thirteen use cases](docs/guides/USE_CASES.md) and [twenty stress tests](docs/guides/STRESS_TESTS.md) | Smaller mechanisms, primitives, semantic boundaries and checked counterexamples |

The [Bitcoin mathematical guide](docs/bitcoin/BITCOIN_GUIDE.md) develops its notation,
properties, assumptions, primitives, and worked examples in a
[37-page PDF](presentations/bitcoin-mathematical-guide.pdf).

A property definition, a reusable proof rule and a theorem about a particular
protocol are different artifacts. The exact proposition determines what is proved;
a theorem name or an executable fixture does not establish a stronger claim.

## Verification and maintenance

The production audit follows dependencies of every safe library declaration,
including private helpers. The compiled checker also replays their complete
dependencies into a fresh kernel environment to check the proof bodies.
It permits only Lean's standard `propext`,
`Classical.choice` and `Quot.sound` axioms. Domain assumptions are explicit
premises, while choices built into the model still require semantic review.

See [verification and semantic boundaries](docs/audits/VERIFICATION.md), the
[current validation record](VALIDATION.md) and the
[readiness assessment](docs/audits/READINESS.md). The library supports theoretical
protocol work; its reference services are not deployed implementations.
Bitcoin algorithm correspondence and network settlement remain incomplete.

For contributions, use [development and reproducibility](docs/DEVELOPMENT.md).
Keep the original formalization intact, run the relevant checks, and refresh
tracked documentation and checksums. Superseded experiments and review reports
remain recoverable from Git; [review records](review/README.md) identifies the archive.
