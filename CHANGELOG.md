# Unreleased

## 2026-11-22 — hosted validation

- Full Ubuntu x86_64 validation passed at `9a8f619a5`: 324 production modules,
  independent kernel replay and 41 certificates / 515 requirements, followed by
  the native Rust and WebAssembly checks. See `VALIDATION.md` for exact evidence.

## 2026-11-15–17 — integrated library and contribution workflow

- Integrated the Lean 4.34.1, Sybil, library and Rust branches while preserving
  the earlier audit repairs and their provenance.
- Added metadata validation for 48 active catalog entries and 94 Lean references;
  kept two incomplete data-access templates outside the active catalog.
- Added PR contribution and semantic-review criteria, source-bound Core/full CI
  receipts, and direct comparison of validation inputs with committed Git blobs.
- Kept machine checks, historical evidence, human approval and deployment
  assumptions separate. Simplified the README and library navigation.

## 2026-11-01 — Lean 4.34.1 toolchain

- Moved to Lean 4.34.1 with mathlib, Duper and lean-auto at their v4.34.1 releases
  (Lean 4.35 is not used because Duper has no compatible release). No theorem,
  requirement or bundle statement changed; recorded evidence, source fingerprints
  and requester-sealed specifications from the 4.19 toolchain must be regenerated.
- Converted type-carrying structure definitions (games, machines, services,
  bundles and similar) to `abbrev` so rewriting sees through them under 4.34.
- Ported the kernel replay to the module-system API: Dovetail modules are read
  from their `.olean` files and replayed against an extension-free trusted import
  of the external dependencies. Repeated theorems with an identical statement are
  now accepted, and every repeated proof is still kernel-checked.
- Replaced the private axiom-collection helper with a shared, fail-closed
  collector in `Dovetail.Protocol.AuditBackend`, used by `Audit.lean` and tests.
- Split CI into an automatic Core workflow (manifest, build, axiom audit) and a
  hand-started full Validate workflow that uploads regenerated evidence.
- Passed full validation for 287 modules and 433 named requirements, the axiom
  audit of 13,379 safe declarations and an independent kernel replay of 13,284
  unique declarations.

## 2026-10-12 — five GDoc follow-ups

- Separate state invariance from finite-bad-prefix safety; add type-indexed history
  safety and inductive bridges over actual arena runs.
- Finish derived-accounting and exact-payment names throughout auction, shared
  mechanisms and use cases, with callers and certificate scope notes migrated.
- Connect the auction participation certificate to its context's outside option;
  test that raising the benchmark can break IR without changing incentives.
- Extract persistence/finality proofs and derive irreversible completion as
  eventual completion plus persistence.
- Remove duplicate implementation predicates in favor of the existing
  `Implementation.Specification`, exercised by Congestion.


## 2026-10-12 — implement the final property audit

- Added participant-level atomic commitment, actual-abstention participation,
  coalition execution coverage, adaptive decision histories, explicit privacy
  horizons, and a controller-to-profile bridge preserving retained memory.
- Added own-execution leader-election and retained-private-coin certificates;
  named exact Bitcoin issuance accounting and actual-abstention IR requirements.
- Renamed numerical price bands, eventual view agreement, exact payment balance
  and nonnegative revenue to state their precise promises. Removed the former
  `NoArbitrage`, `EventualConsistency` and auction/combinatorial `no_deficit` names.
  Bounded threat privacy is directly `BoundedConfidentiality`, without aliases.
- Migrated production callers, report labels, semantic regressions and guides;
  added evidence-kind catalog notes and six interactive website illustrations.
- See [the implementation record](audits/IMPLEMENTATION_2026-10-12.md) for the
  complete R1–R18 disposition, validation evidence and remaining external boundaries.

## 2026-09-22 — executable Rust subset and checked lowering

- Added a pinned, type-checked Rust protocol subset with records, enums, bounded
  arrays, helpers, explicit async effects and runnable native node processes.
- Added checked structured-source lowering, object execution, trace/progress and
  global controller/deviation correspondence, plus compiled auction reporting-game
  settlement, equilibrium and individual-rationality proofs.
- Added immutable evidence/replay, exact claim-type and axiom auditing, automatic
  decidable refutations, native TCP demonstrations and compiler regressions in CI.
- Proved all 13 native arithmetic operations over all `u64` inputs, recursive
  expression/operand evaluation, all 15 instruction opcodes and finite interpreter-call
  sequences through Hax/Aeneas extraction and Lean bridges. Extended compiler
  context preservation to pooled, arbitrary-memory coalitions with joint actions.
- Source normalization, native executor/transport correspondence and the remaining
  distributed protocol obligations are unfinished; see `rust/README.md`.

## 2026-09-22 — faster exact public-budget allocation

- Added project-cost Residual-Budget Greedy for approval ballots, with direct Lean
  proofs of the original exact FJR requirement and feasibility, including free
  projects and a zero treasury; integrated it into the actual settlement handler.
- Removed voter-subset and numeric-score enumeration from general-score GCR;
  proved observed-utility supporter groups cover every eligible coalition.
- Used concrete virtual-balance arrays and a materialized capped-payment traversal,
  with a refinement proof connecting the traversal to the payment specification.
- Added certified approval scan and score-proposal bounds, a proved one-voter
  knapsack boundary, and reproducible compiled benchmarks against the old binary.
- Passed full validation for 255 modules and 405 named requirements, plus an
  independent kernel recheck of all 10,763 safe declarations.
- Checked 502 small elections against independent references and exhaustive FJR
  checks, plus large voter/project counts and scores of 10^15. Tie outcomes may
  change; strategic truthfulness is still disproved by the existing witness.

## 2026-09-22 — participatory budgeting from published fairness requirements

- Fixed a public-literature-derived challenge before implementing the protocol.
- Implemented the known Greedy Cohesive Rule with executable exhaustive search;
  proved arbitrary-size integer-score FJR, budget feasibility, exhaustiveness and approval EJR.
- Added a durable treasury service, arbitrary adaptive-client conservation and replay
  protection, and exact DSL settlement in `m+1` service calls.
- Added reusable Program invariant rules and typed request-list/metering bridges.
- Added majority-capture and profitable-reporting witnesses, a compiled JSON-lines
  demo, independent finite checks, a v3 certificate and explicit platform assumptions.
- Documented expensive search, fixed closed ballots, integer scores, strategic
  manipulation and the absence of external review or deployment claims.

## 2026-09-21 — multi-unit auction research foundations and restricted results

- Formalized the published unrestricted better-than-half DSIC existence question
  with real monotone valuations, feasible allocations, payments and uniform value-query budgets.
- Added adaptive query programs, exact trace accounting and an indistinguishability proof.
- Proved the known fixed-range obstruction through a direct linear query lower
  bound and its uniform polynomial-budget impossibility consequence.
- Proved a two-query, two-bidder truthful baseline, its sharp half-welfare bound,
  and a profitable deviation against maximum-value normalization of a truthful rule.
- Added audited regressions and a research-status document. The unrestricted
  problem remains unsolved; no certificate or axiom claims otherwise.

## 2026-09-21 — descriptive presentation and complete worked proof

- Replaced the introductory slide narrative with explicit notation and a
  mathematical/DSL/proof walkthrough of an atomic two-account transfer protocol.
- Added a separately checked teaching example proving conservation for every
  DSL client and immediate/delayed duplicate suppression, with complete Lean proofs.
- Revised the PDF and timed notes around the worked example; retained a shorter
  survey of property definitions and existing protocol results.

## 2026-09-21 — documentation and technical presentation

- Added a documentation hub, executable Lean tutorial, formalization guide,
  DSL reference and mathematical property reference.
- Added generated indexes covering all production modules and every certified
  requirement, with checks against the recorded Lean input fingerprint.
- Added a 25–30 minute PDF introduction, editable Typst source, speaker notes and
  a pinned reproducible build with pagination and text-bound checks.
- Kept the original design and production proof snapshot unchanged; checked the
  new teaching example separately against the actual service interpreter.

## 2026-09-21 — coalition-resistant shared infrastructure

- Added executable cross-monotone cost sharing, greatest-affordable-set and population-size
  termination proofs, and symbolic strong group strategyproofness.
- Proved a separate expected-payoff theorem for arbitrary correlated lotteries and a
  reusable bridge to actual private-memory coalition executions at fixed true values.
- Proved transferable reporting resistance for coalitions of truthful beneficiaries.
- Proved overlapping-resource exact funding, escrow bounds, opt-out, participation,
  monotone admission and resistance to independent coalition provision.
- Added checked bribery, ex-ante insurance, welfare, withdrawal and truncated-algorithm
  boundaries; a 29-requirement v3 manifest, typed policies, compiled demo and regressions.

## 2026-09-21 — local broadcast execution, resource mechanisms and private query services

- Proved broadcast local `Process` interpretation, session interleaving/fairness transfer,
  shared authenticated transport routing, countable-task fair scheduling and durable
  crash/restart; separated generic network and processor conformance contracts.
- Added a verified executable finite optimizer and complete resource-assignment generator,
  symbolic complementary-bundle VCG incentives, public feasibility/welfare, bounded
  operational escrow and private-memory attack bridges; checked coalition and greedy
  optimizer failures.
- Added normalized exponential selection, exact integer/rational-weight sampling,
  whole-record query sensitivity and accuracy; proved full-transcript DP and enforced
  accounting for arbitrary adaptive randomized DSL clients. Checked a sampler side-channel
  counterexample.
- Added three v3 certificates, a compiled reference demo, regression/policy tests and
  authoring/readiness documentation. All new domain premises remain explicit predicates.

## Earlier unreleased work

- Added validated asynchronous Byzantine reliable broadcast for arbitrary membership
  sizes and payloads: cross-time agreement, honest-source validity, faulty-source
  totality, provenance, external validity, finality and honest communication bounds.
- Added labeled asynchronous executions, weak-fairness progress/collection rules,
  constructive cyclic schedules and an exact full-history probabilistic-arena adapter.
- Added a 24-requirement v3 broadcast manifest, raw-trace conformance and separate
  network/processing assumption packages, executable attack/mutation traces, a third
  demo, and infinite fair-silence/unbounded-delay counterexamples.
- Strengthened the routine axiom audit to select all library declarations by module,
  covering unreferenced private helpers found outside the earlier namespace audit.

- Added typed assumption packages, composition, v3 manifests and per-claim allow/ban policy;
  retained strict recursive logical-axiom rejection and documented model-policy coverage.
- Added separate hardware integrity, rollback, observation and responsiveness contracts,
  their theoretical example and checked counterexamples to conflating their guarantees.
- Added dynamic task/channel allocation, delegation, blocking joins and iteration with
  runtime authorization and a generic freshness invariant; certified an actual mailbox run.
- Generalized Clarke truthfulness to finite outcomes/populations with rational valuations,
  and quorum agreement to parameterized populations, thresholds and value types.
- Proved adaptive approximate-DP composition, finite transcript budgets and exact pairwise
  excess characterization; added nonzero-delta and failed-pure-privacy regressions.
- Added potential-based convergence and a routing instantiation, plus cost-efficiency and
  griefing property interfaces; expanded discovered manifests and regression validation.

- Added resumable local participant programs, complete controller/coalition deviation
  representation, source-game Nash correspondence and concrete history realization.
- Added symbolic second-price auction proofs for arbitrary finite bidder counts and
  natural currency, linked to the executable finite winner/price implementation.
- Proved full-lifetime coalition transcript/memory simulation with one permitted
  public-result disclosure, and transported it to a durable reference server.
- Added executable append-log preparation/commit/crash/recovery, materialized-ledger
  proofs, a compiled demonstration, timed service-window deadlines and actual trace costs.
- Added a positive-fee participation counterexample and an approximate net-incentive bound.
- Expanded the default certificate to 33 requirements and added v2 typed assurance
  reports, checked conditional dependencies and jointly satisfiable deployment contracts.
- Added auction and executable regressions; retained v1 manifest compatibility.


- Added the agent-authored verification pipeline and sealed-auction certificate, with
  active coalition privacy, actual-execution incentives, settlement and failure boundaries.
- Added typed service programs, runtime channel semantics, linking, composition, exact
  service refinement, execution-derived games and service-call cost instrumentation.
- Added continuous infinite/finite execution agreement, regular conditional execution
  utilities, finite public-time sequential assessments, failure coupling and adaptive pure DP.
- Added operation-history linearizability for the two-call CAS model.
- Installed pinned Duper/lean-auto with a proof-reconstruction audit; extended validation
  with pipeline and CLI rejection regressions and documented the authoring workflow.

- Repaired event ordering, cross-time agreement, abort/effect atomicity, evidence-based
  accountability, and nonempty operational environment classes.
- Derived Bayesian IC and interim IR from prior-conditioned actual payoff, with
  integrability and supported-type obligations and an approximate IC-to-IR theorem.
- Added private-memory controllers, iterated pooled attacks, active confidentiality,
  stateful Byzantine correctness, step couplings and infinite observation-law uniqueness.
- Separated private work, query and reply tapes; prevented oracle queries from exposing
  or overwriting all private memory. Retained identity ownership cannot burden outsiders.
- Added integrated expected-time drift, deposit enforcement, and a Bellman-to-game bridge.
- Added binding multi-round auction admission/settlement, conservation, arena/payoff
  bridges and arbitrary-memory unilateral payoff bounds under the explicit service schedule.
- Added chronological ideal HTTPS authentication with prior server-event correspondence.
- Added audited semantic regressions, umbrella/catalog freshness checks, and a CI workflow.
- Recorded the original design, historical semantic review, repair status and scope limits.

- Initialized Git history with the original 0.2.0 source snapshot.
- Documented tool installation, repository layout, validation side effects,
  generated-file maintenance, and checksum regeneration.
- Added a repository readiness assessment and local setup notes.
- Ignore Python bytecode and dependency directories supplied through symlinks.

# 0.2.0 — integrated stress suite

- Preserved the uploaded foundation and four-player assurance example.
- Added twenty worked topics with positive proofs and failure witnesses, including
  blockchain, HTTPS, TEE rollback, privacy, concurrency and mechanism design.
- Added finite certificates checked against Lean transition functions, plus their
  embedding into the original arena. Imported graph safety flags are not trusted.
- Added rational finite games, real-payoff bridges, one-shot arena embeddings and
  randomized-deviation bounds.
- Implemented all five approved extension layers: interactive primitive contracts,
  strong linearization and progress clocks, measure-valued dynamics, resource-bounded
  adversaries, and economic principals with explicit implementation requirements.
- Closed the original finite/infinite execution marginal gap and used it to prove
  almost-sure leader-election termination.
- Added probability/utility/coalition refinement proof rules, exact privacy samplers,
  protected state across oracle calls and executable ideal hardware interfaces.
- Added a 95-reference checked catalog, two technical guides, reproducible exploration
  and certificate generation, and a combined validation command.

Scope: a checked semantic/proof foundation and stress suite. Full protocol synthesis,
cryptographic/physical realization, general continuous infinite-game semantics and the
CAS operation-history linearization proof remain separate work.
