# Dovetail documentation

Start a [live voting or Ethereum demo](LIVE_DEMOS.md), or
[submit a library contribution through Dovetail](LIBRARY_CONTRIBUTIONS.md#submit-through-dovetail).

Dovetail is a Lean library for specifying protocols, their information flow and
adversaries, and proving properties of their actual mathematical executions.
An author or agent supplies the protocol and proofs. The checker verifies the
listed propositions and audits their logical dependencies.

## Start here

The [40-page illustrated guide](../presentations/dovetail-illustrated-guide.pdf)
combines an example-led introduction, execution and proof diagrams, worked studies,
and a compact reference to properties, assumptions, primitives, and APIs.
Its [source, build instructions, and scope](ILLUSTRATED_GUIDE.md) are included.

1. [Getting started](guides/GETTING_STARTED.md): build the library and check a small,
   fully worked service and client.
2. [Formalization](reference/FORMALIZATION.md): states, observations, randomness, private
   memory, executions, utilities and the verification boundary.
3. [DSL reference](reference/DSL_REFERENCE.md): typed service programs, local processes,
   concurrency, asynchronous scheduling and their proved connections.
4. [Property reference](reference/PROPERTY_REFERENCE.md): mathematical definitions and the
   quantifiers that distinguish different guarantees.
5. [Protocol authoring](reference/PROTOCOL_PIPELINE.md): assemble a model, requirements,
   certificate and manifest; [assumption packages](reference/ASSUMPTIONS.md) make conditional
   claims and policy choices explicit.

For executable Rust protocols, read the [Rust channel-machine team guide](RUST_CHANNEL_MACHINE.md):
machine state, communication, the mathematical connection, proof boundaries,
worked source/runtime/Lean examples, end-to-end tests and implementation tradeoffs.

The [PDF introduction](../presentations/dovetail-introduction.pdf) follows this
path with a complete [transfer protocol and proof walkthrough](guides/RETRY_PAYMENT_WALKTHROUGH.md),
then surveys four larger developments. Its [source and build instructions](../presentations/README.md)
and [speaker notes](../presentations/NOTES.md) are included.

The [Bitcoin mathematical guide](bitcoin/BITCOIN_GUIDE.md) provides a
[PDF companion](../presentations/bitcoin-mathematical-guide.pdf) with definitions,
worked executions, assumption and primitive comparisons, and the distinction
between validation safety and network settlement.

## Choose an example

| Goal | Guide | Main distinction |
| --- | --- | --- |
| Private bidding, durable settlement | [Sealed auction](guides/AUCTION_PIPELINE.md) | Truthful unilateral reporting versus collusion; permitted disclosure |
| Byzantine asynchronous dissemination | [Reliable broadcast](guides/RELIABLE_BROADCAST.md) | Safety under arbitrary schedules versus liveness under fairness |
| Allocate complementary resource bundles | [Combinatorial allocation](guides/COMBINATORIAL_AUCTION.md) | Exact optimization and DSIC versus coalition failure |
| Answer adaptive queries privately | [Private selection](guides/PRIVATE_SELECTION.md) | Full-transcript differential privacy with an enforced budget |
| Fund shared resources despite collusion | [Shared infrastructure](guides/SHARED_INFRASTRUCTURE.md) | Fixed-value coalition resistance; stronger guarantees for beneficiaries |
| Fund complete workloads despite alias fragmentation | [Fragment funding](research/FRAGMENT_FUNDING.md) | Random alias populations; subset-only demands and no transfers; novelty unestablished |
| Study truthful multi-unit auctions with value-query limits | [Open multi-unit problem](research/MULTI_UNIT_AUCTIONS.md) | Unresolved target; proved fixed-range lower bound and tight two-bidder baseline |
| Allocate a public budget with proportional representation | [Participatory budgeting](research/PARTICIPATORY_BUDGETING.md) | Exact FJR, polynomial approval search, score-search bounds and replay-safe settlement; manipulation boundary |
| Validate proof-of-work branches and UTXOs | [Bitcoin consensus](bitcoin/BITCOIN.md) | Supply and valid fork choice versus conditional mining risk; incomplete Core realization |
| Analyze stablecoin crashes and capital requirements | [Stablecoins](guides/STABLECOINS.md) | Rational Terra run, reserve safety, endogenous demand risk and minimum collateral |
| Compare smaller economic and consensus models | [Thirteen use cases](guides/USE_CASES.md) | Different incentive concepts and explicit failure witnesses |
| Explore primitives and semantic edge cases | [Twenty stress tests](guides/STRESS_TESTS.md) | Positive proofs and counterexamples in bounded and symbolic models |

The generated [protocol catalog](reference/PROTOCOL_CATALOG.md) lists **every manifest and
every certified requirement name**, including boundary results. The generated
[module index](reference/MODULE_INDEX.md) links every production Lean module. These are
navigation aids; theorem statements remain the authoritative mathematical claims.

## Read, extend, or audit

- **Protocol designer:** start with the formalization, a domain example and the
  authoring guide. State the observer and adversary before selecting properties.
- **Lean contributor:** use [development](DEVELOPMENT.md), the DSL reference and
  module index. [Extensions](theory/EXTENSIONS.md) and [theory extensions](theory/THEORY_EXTENSIONS.md)
  explain additional reusable foundations.
- **Reviewer:** compare [the original design](ORIGINAL_FORMALIZATION.md),
  [verification and semantic boundaries](audits/VERIFICATION.md),
  [readiness assessment](audits/READINESS.md) and [validation evidence](../VALIDATION.md).
  Superseded reports and experiments are recoverable from Git; see [review records](../review/README.md).

## Repository map

| Location | Purpose |
| --- | --- |
| `Dovetail.lean`, `Dovetail/` | Audited umbrella and production theory, DSL, mechanisms and examples |
| `protocols/` | JSON manifests selecting Lean bundles, certificates and assumption audits |
| `scripts/dovetail.py` | Manifest checker; it does not generate a protocol or proof |
| `tests/`, `Audit.lean`, `scripts/kernel_replay.py`, `Catalog.lean` | Semantic regressions, axiom audit, proof-body replay and checked reference catalog |
| `stress/` | Exploration tools, finite certificates and coverage metadata |
| `*Demo.lean` | Executable reference demonstrations, separate from physical deployment |
| `scripts/validate.py` | Full proof, regression, demo and manifest validation |
| `review/protocol-output.json`, `VALIDATION.md`, `review/` | Recorded verification reports and audit evidence |
| `docs/`, `presentations/` | Learning material, checked tutorial, reference guides and PDF source |
| `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` | Pinned compiler, build targets and dependencies |

The [readiness assessment](audits/READINESS.md) distinguishes theoretical verification
from deployment. The existence of a property definition does not mean every
example proves it; a certificate proves its exact, explicitly listed propositions.

The [final-audit implementation record](../audits/IMPLEMENTATION_2026-10-12.md) maps
repaired property definitions to actual callers, certificates and semantic regressions.

- [Five GDoc implementation follow-ups](../audits/GDOC_FOLLOWUPS_2026-10-12.md): safety, accounting, operational IR, persistence and implementation.

The [library catalog](LIBRARY.md) separates properties, proofs, primitives and templates, with explicit historical check and human review status.
Use the [library contribution workflow](LIBRARY_CONTRIBUTIONS.md) and its semantic
review criteria when extending it; [validation evidence](reference/VALIDATION_EVIDENCE.md)
records the exact sources and checks behind a result.
