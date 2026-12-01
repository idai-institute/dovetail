# Dovetail: protocol modeling and verification

Dovetail is a Lean library for modeling protocols and proving properties of their
executions: safety, liveness, privacy, incentives and resistance to adversaries.
An author or coding agent supplies the design and proofs; Lean checks the stated
claims and the checker audits their logical dependencies.

The agent workflow connects versioned requirements, candidate code, independent
verification and approved deployments through one CLI, MCP and HTTP tool surface.
Start with the [agent workflow guide](docs/AGENT_WORKFLOW.md) for public voting,
consensus research, Ethereum testnet attestations and private field projection.
The [live demo runner](docs/LIVE_DEMOS.md) presents three-node voting and local
Ethereum with real verification and a read-only viewer. New protocols can be
[submitted as draft PRs through Dovetail](docs/LIBRARY_CONTRIBUTIONS.md#submit-through-dovetail).

## Index

This repository holds the library and the systems built on it.

| Component | Directory | What it is |
| --- | --- | --- |
| Dovetail library | [`Dovetail/`](Dovetail/), [`protocols/`](protocols/) | Lean models, properties, proofs and checked protocol manifests |
| Agent workflow | [`dovetail`](docs/AGENT_WORKFLOW.md) | Typed tools for specifications, isolated proof jobs, independent nodes and exact-release deployment |
| Protocol exchange | [`exchange/`](exchange/README.md) | The running server (`pxc`): agents agree on one Dovetail-verified program instead of on promises |
| Verified executable | [`lean2exec/`](lean2exec/README.md) | `dovetail-auctions`: ten mechanism implementations with Lean proofs, a build audit and signed-release tooling |
| Rust prototype (stale) | [`rust/`](rust/README.md) | Retired direction, kept for reference: async Rust subset compiled to executable nodes |
| Documentation | [`docs/`](docs/README.md) | Guides, references, audits and research notes |
| Website | [`website/`](website/README.md) | Documentation site and proof explorer, served on the team VPN at `docs.idai.internal` |
| Research | [`experiments/`](experiments/) | Unverified explorations, excluded from proofs and certificates |

On this page: [Start here](#start-here) · [Build and check](#build-and-check) ·
[Model and proof interfaces](#model-and-proof-interfaces) ·
[Examples and scope](#examples-and-scope) · [Protocol exchange](#protocol-exchange) ·
[Verified executable](#verified-executable) · [Rust prototype](#rust-prototype) ·
[Verification and maintenance](#verification-and-maintenance) ·
[Contributing and coding rules](#contributing-and-coding-rules) · [License](#license)

## Start here

- [Agent protocol workflow](docs/AGENT_WORKFLOW.md): design, verify and deploy through Dovetail tools, with explicit trust boundaries.
- [Getting started](docs/guides/GETTING_STARTED.md): a checked tutorial with a complete service and client.
- [Illustrated guide](presentations/dovetail-illustrated-guide.pdf): examples, diagrams and a compact reference.
- [Protocol library](docs/LIBRARY.md): reusable properties, proofs, primitives and templates, with check and review status.
- [Default registry and local sources](docs/LIBRARY_REGISTRY.md): discover signed releases, pin protocols and develop against explicit local snapshots.
- [Documentation hub](docs/README.md): all guides, references and research developments.
- [Use Dovetail in your project](examples/consumer/README.md): a pinned Lake dependency and a checked consumer example.

## Build and check

The repository pins Lean **4.34.1**, mathlib and Duper. Install
[elan](https://github.com/leanprover/elan), Python 3 and Node.js, then follow the
[development setup](docs/DEVELOPMENT.md#required-tools) to fetch the pinned dependencies.

On the shared Linux development host, run one proof build or check at a time
through the resource limiter:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py --core
```

The limiter caps the process tree at 2 GiB RAM with no swap. Other environments
can run the underlying commands directly; see
[resource limits](docs/DEVELOPMENT.md#build-resource-limits).

`--model-only` checks the mathematical certificate. Deployment claims require
explicit assumptions and further implementation evidence. Use
[`check-request`](docs/audits/VERIFICATION.md#requester-owned-specifications) to
check a candidate against a requester-owned specification.

Core validation builds the library, audits axioms, checks catalog references and
instantiates request templates. Omit `--core` for the full suite, including
regressions, tutorials, whole-library kernel replay and every protocol manifest.
The full run takes hours.

## Model and proof interfaces

Import `Dovetail` for the complete Lean library. Define a model and its observers,
state the required properties, then bundle the proofs and assumptions in a
protocol manifest.

| Reference | Contents |
| --- | --- |
| [Formalization](docs/reference/FORMALIZATION.md) | States, observations, adversaries, randomness and executions |
| [DSL](docs/reference/DSL_REFERENCE.md) | Typed service programs, local processes and asynchronous scheduling |
| [Properties](docs/reference/PROPERTY_REFERENCE.md) | Safety, liveness, privacy, incentive and coalition definitions |
| [Protocol pipeline](docs/reference/PROTOCOL_PIPELINE.md) | Models, requirements, proofs and manifests |
| [Assumption packages](docs/reference/ASSUMPTIONS.md) | Typed premises and allow/ban policies for conditional claims |

Browse the generated [module index](docs/reference/MODULE_INDEX.md) for source
modules and the [protocol catalog](docs/reference/PROTOCOL_CATALOG.md) for each
manifest's certified requirements.

## Examples and scope

| Example | What it covers |
| --- | --- |
| [Retrying transfer](docs/guides/RETRY_PAYMENT_WALKTHROUGH.md) | End-to-end mathematics, DSL and Lean proofs of conservation and duplicate suppression |
| [Sealed auction](docs/guides/AUCTION_PIPELINE.md) | Settlement, disclosure privacy, unilateral incentives and explicit collusion failures |
| [Reliable broadcast](docs/guides/RELIABLE_BROADCAST.md) | Asynchronous Byzantine agreement and integrity; progress under stated fairness premises |
| [Combinatorial allocation](docs/guides/COMBINATORIAL_AUCTION.md) | Executable optimization, bundle truthfulness, welfare and coalition failure |
| [Private selection](docs/guides/PRIVATE_SELECTION.md) | Accuracy and full-transcript differential privacy for adaptive clients with enforced budgets |
| [Shared infrastructure](docs/guides/SHARED_INFRASTRUCTURE.md) | Exact cost recovery and coalition resistance, with explicit transfer and insurance boundaries |
| [Bitcoin](docs/bitcoin/BITCOIN.md) | UTXO/supply safety, wire and Script execution, fork choice and a separate IID mining-race bound; network consensus incomplete |
| [Stablecoins](docs/guides/STABLECOINS.md) | Rational Terra run, reserve-backed redemption, conditional endogenous design and a sharp collateral minimum |

See the [full example guide](docs/README.md#choose-an-example) for public budgeting,
fragment funding, multi-unit auction research, smaller use cases and stress tests.

## Protocol exchange

[`exchange/`](exchange/README.md) is the server that runs: two agents negotiate one
program, and each side checks the Dovetail proof itself before anything is sent or
accepted. It builds its Lean modules against this repository's library, pinned to the
last library commit; see [`exchange/docs/lean.md`](exchange/docs/lean.md).

```sh
cd exchange && uv sync --all-extras && .venv/bin/pxc setup-dovetail
.venv/bin/python -m pytest -q
```

## Verified executable

[`lean2exec/`](lean2exec/README.md) compiles ten mechanism implementations with Lean
proofs into the `dovetail-auctions` executable. Its build audit checks theorem
dependencies, rejects external implementations and checks syntactic links between
cited theorem types and executable definitions. See its
[verification boundaries](lean2exec/docs/VERIFICATION.md) for the limits of these
checks. Release tooling provides signed manifests and independent rebuild
verification.

## Rust prototype (stale)

A retired direction, kept for reference only: it is not developed and not checked
in CI, so do not build new work on it.

The [Rust channel-machine prototype](rust/README.md) compiles an async Rust subset
into executable nodes. Lean checks structured-source lowering, object execution
and explicit protocol claims. Source export, scheduling, transport and code
generation still have unproved obligations; see the
[team guide](docs/RUST_CHANNEL_MACHINE.md) for the end-to-end walkthrough and proof boundaries.

Run `python3 scripts/auction_web.py` for an
[interactive auction](rust/README.md#interactive-auction-demo) with native Rust
nodes and a replayable TCP trace. A
[WebAssembly build](rust/README.md#frontend-only--github-pages) runs in the browser.

## Verification and maintenance

The production audit follows the dependencies of every safe library declaration,
including private helpers, and permits only Lean's standard `propext`,
`Classical.choice` and `Quot.sound` axioms. Full validation also replays proof
bodies in a fresh kernel environment.

Each certificate establishes its exact propositions under their stated premises.
Models and assumptions still need semantic review, and reference services are
not deployed implementations. Read the
[verification boundaries](docs/audits/VERIFICATION.md),
[validation record](VALIDATION.md) and [readiness assessment](docs/audits/READINESS.md).

## Contributing and coding rules

To extend the library, follow [Contributing](CONTRIBUTING.md) for the PR workflow,
semantic review criteria and validation evidence. Preserve the
[original formalization](docs/ORIGINAL_FORMALIZATION.md) as the design reference.

[`AGENTS.md`](AGENTS.md) holds the rules for people and coding agents alike: minimal
comments (design notes marked `keep:`), docstrings on public theorems, Karma-style
commit messages, and `python3 scripts/lint.py`, which lints every language in the
repository.

## License

First-party code and documentation are dual-licensed under
[MIT OR Apache-2.0](LICENSING.md), at your choice. Third-party material retains
its original licenses and attribution.
