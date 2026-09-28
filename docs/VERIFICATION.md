# Verification and semantic boundaries

The intended model is [the original formalization](ORIGINAL_FORMALIZATION.md).
The current [formalization guide](FORMALIZATION.md), [property definitions](PROPERTY_REFERENCE.md)
and source propositions describe what each theorem establishes. A property name,
certificate label or English description is not itself a proof of that property.

This document consolidates the earlier semantic and verifier audits. Their full
reports, failed experiments and historical logs remain in Git at `c0ee316`.
Current execution evidence is recorded in [VALIDATION.md](../VALIDATION.md).

## Logical dependencies

[`Audit.lean`](../Audit.lean) audits every safe declaration defined by a production
Dovetail module, including private helpers and declarations outside the `Dovetail`
namespace. It recursively checks their dependencies and permits only `propext`,
`Classical.choice` and `Quot.sound`. Extra axioms, `sorryAx` and native-decision
axioms fail the audit. Compiler-generated unsafe implementation stubs are not
logical declarations available to proofs and are excluded as roots.

Every production module must be explicitly imported by `Dovetail.lean`; the full
validator checks that inventory. Finite proofs use kernel reduction through
`decide` or `decide +kernel`. An independent `lean -t0 -j1 Audit.lean` run checks
imports with proof trust disabled. Local proof commands use the
[resource-limited runner](DEVELOPMENT.md#build-resource-limits).

Domain premises are ordinary typed propositions passed to conditional theorems.
[Assumption packages](ASSUMPTIONS.md) organize them and let policies allow or ban
their declared dependencies. Packages do not constrain a modeling choice already
built into a transition, observation function or utility definition. A joint
witness shows that a package is consistent, not that a physical deployment meets it.

## Certificate verification

The CLI builds the target, then invokes the precompiled
[`DovetailAudit`](../DovetailAudit.lean) executable. Its
[backend](../Dovetail/Protocol/AuditBackend.lean) loads the target `.olean` as data
with persistent extensions disabled. It resolves the exact bundle, certificate,
assurance and assumption-audit declarations, checks their types and definitional
attachments, and recursively audits their logical dependencies.

Metadata is decoded by traversing normalized Lean expressions and their expected
constructors. The backend does not parse target-controlled pretty-printer output.
This prevents a custom unexpander from hiding a banned assumption or falsifying a
requirement description. The backend's command syntax is compiled independently
of the target, so target command macros cannot replace the post-compilation checks
or forge their output. Package composition uses transparent member lists with a
proof of uniqueness rather than an opaque equality-based computation.

[`test_pipeline_cli.py`](../tests/test_pipeline_cli.py) exercises hostile macros
and unexpanders, unfinished and wrong-typed proofs, wrong-bundle attachments,
forged metadata and axiom output, and allow/ban policy decisions. All 14 v1
manifests are still active; their package-policy status is `not-audited`, while
their logical dependencies are audited. The ten v3 manifests have typed policies.

Report fingerprints include all local Lean source files, including custom nested
libraries, plus every protocol manifest, `scripts/dovetail.py`, the toolchain,
dependency lockfile and optional `lakefile.toml`, in a stable order. Directory
aliases are followed with cycle detection; `.git` and `.lake` are excluded.
Dependency contents are represented by the lockfile, so this is not an
attestation of mutable dependency checkouts or installed compiler binaries.
Each report also records the exact manifest hash. The CLI rechecks sources and
manifest bytes after verification; documentation generation checks both
fingerprints before accepting reports as current.

Compiling arbitrary Lean code can execute metaprogram I/O with the caller's
permissions. The isolated audit backend protects verification after compilation;
the CLI does not provide an operating-system sandbox for hostile source builds.

## Semantic regression coverage

| Boundary | Current evidence |
| --- | --- |
| Linearizability preserves process order and real-time order, including pending operations | `Properties/Histories.lean`, `tests/SemanticRegressions.lean` |
| Operational contracts require a nonempty admissible environment class | `OperationalContext.lean`, semantic regressions |
| Agreement distinguishes a snapshot from decisions made at different times | `Properties/Trace.lean`, `tests/UseCaseRegressions.lean` |
| Atomicity relates commit/abort outcomes to actual effects | `Properties/Protocol.lean`, semantic regressions |
| Accountability requires linked evidence and eventual publication under its stated progress premise | `Properties/Trace.lean`, semantic regressions |
| Active privacy quantifies over the same attacker code and environment on equivalent inputs | `Controllers.lean`, `Coupling.lean`, auction regressions |
| Bayesian utilities are posterior expectations of the execution payoff | `Bayesian.lean`, `ContinuousBayesian.lean`, semantic and pipeline regressions |
| Stateful attackers retain private memory; activation controls when that memory can change | `Controllers.lean`, `tests/BoundaryRegressions.lean` |
| Service availability, platform conformance and positive participation costs are explicit premises or counterexamples | `tests/AuctionRegressions.lean`, `tests/TheoryRegressions.lean` |

The [property reference](PROPERTY_REFERENCE.md) gives the mathematical definitions.
The [test sources](../tests/SemanticRegressions.lean) retain both positive witnesses
and counterexamples to overly weak specifications.

## Boundaries that remain substantive

- Integrity, no-rollback and pointwise observation predicates do not establish
  execution privacy. A platform can preserve its secret payload while adding it
  to a public version counter. The promoted
  [boundary regressions](../tests/BoundaryRegressions.lean) prove that all supplied
  hardware packages can hold while this transition leaks information.
- The sealing primitive is an integrity abstraction. Its restore-success bit
  reveals whether a guessed plaintext matches; a checked witness recovers a
  Boolean secret. It is not a confidential-storage primitive.
- The basic `Protocol.Network` arena has a stateless scheduler interface. Its
  all-active controller composition can update an unselected port's memory on
  a hidden global step. Stateful asynchronous scheduling is provided separately
  by `Protocol.Async`; it is not implicit in the basic arena.
- Concurrent scheduling selects installed code; it does not model arbitrary
  replacement of that code. Code choice and service authorization need their
  own explicit model.
- Auction privacy, progress and incentive theorems use different execution
  scopes. They compose only through the stated refinement and platform premises.
- Coalition theorems differ on utility types, identity registration, internal
  transfers and ex-ante insurance. See [shared infrastructure](SHARED_INFRASTRUCTURE.md)
  and [fragment funding](research/FRAGMENT_FUNDING.md).
- Bitcoin amount safety, concrete signature execution and the separate IID
  mining race do not together prove network settlement or cryptographic ownership.
  See [the Bitcoin audit](BITCOIN_AUDIT.md) and
  [open obligations](BITCOIN_OPEN_OBLIGATIONS.md).
- The unrestricted better-than-half DSIC multi-unit question remains open in
  this repository. Its [proved lower bound](research/MULTI_UNIT_AUCTIONS.md)
  applies only to fixed-range optimization.

These distinctions concern the meaning and scope of propositions. Passing the
kernel and axiom checks establishes the stated formal claims, not stronger
informal interpretations or physical implementation conformance.
