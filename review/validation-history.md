# Historical validation records

These records describe their dated source snapshots. Current hosted evidence is
indexed in [VALIDATION.md](../VALIDATION.md); historical statements about missing
CI results, counts and toolchains are not current project status.

## Integration validation — 2026-11-15

The [remote integration record](../review/remote-integration-2026-11-15.md) covers
the merged main, Sybil, library and Rust work together with the preserved local
audit repairs. Under Lean 4.34.1, all **324 production modules** built, the axiom
audit passed for **15,948 safe declarations**, and independent whole-library
kernel replay passed for **15,833 unique declaration names**. All **41 model
certificates / 515 named requirements** passed against that same source snapshot.
Fresh evidence is in [kernel.txt](../review/kernel.txt) and
[protocol-output.json](../review/protocol-output.json); the generated documentation
matches those reports.

All stages of the full regression, tutorial, demo and CLI workflow passed. The
[transcript](../review/remote-integration-validation-2026-11-15.txt) records the first
run's redundant-tactic failure and the successful continuation after the test-only
fix. Production and checker sources were unchanged between those runs. The
[Rust integration log](../review/rust-integration-2026-11-15.txt) additionally records
21 compiler/runtime tests with Lean enabled, channel and web tests, 625 real
WebAssembly executions, and a concrete library-template specification check.
Metadata validation covers **48 active entries and 94 Lean references**; two
templates with unavailable dependencies remain preserved proposals.

All local proof invocations used the unchanged 2 GiB process-tree limiter,
sequentially. Strict documentation and updated PDF builds passed. Experiments
remain outside production proof counts, and the separately pinned
`rust/verification/` extraction project retains its historical validation.
The source fingerprint and detailed scope are recorded in the integration record.

## Historical validation — 2026-10-12

The [five GDoc follow-ups](../audits/GDOC_FOLLOWUPS_2026-10-12.md) passed the full
316-module production build, the axiom audit of **13,533 safe declarations**,
all **25** normal Lean regression/documentation commands, and **six** relevant
Python integration suites. All **41 certificates / 515 named requirements**
passed `check --model-only`, including independent kernel replay of each
certificate's Dovetail proof-dependency closure. Generated documentation matches
the fresh reports in `protocol-output.json`.

The [final source fingerprint, scope and results](../audits/evidence/gdoc-followups-validation-2026-10-12/validation.json)
and [command log](../audits/evidence/gdoc-followups-validation-2026-10-12/validation.log)
record this run. All proof commands used the 2 GiB process-tree limiter,
sequentially. Browser and PDF checks are recorded separately in the same directory.

Before these five changes, the full `scripts/validate.py` baseline also passed,
including every-module kernel replay of all 316 modules. Its
[separate archived record](../audits/evidence/implementation-validation-2026-10-12/validation.json)
binds that broader replay to its own earlier source fingerprint. The follow-up
checks above do not claim to repeat every-module replay.

The Rust compiler has a separate [historical validation record](../rust/VALIDATION.md).

## Historical full-workflow snapshot


The [2026-10-01 semantic audit follow-up](../review/audit-followup-2026-10-01.md)
records the newer 268-module build, strengthened properties, requester-bound
verification, and scoped regression/replay evidence. The full-workflow snapshot
below remains historical.

This full-workflow record covers the 264-module snapshot before the connected
mining increment. Its subsequent [scoped validation](../review/bitcoin-mining-validation.md)
covers 267 modules in the library audit and the expanded 70-requirement Bitcoin
certificate. The counts and fingerprint below retain the recorded full-workflow
snapshot.

The expanded workflow passed locally on **2026-09-29**, including participatory
budgeting, the stablecoin models, the six-requirement Bitcoin proof increment,
maintained boundary regressions and both teaching examples. The Bitcoin increment
also has a [focused validation record](../review/bitcoin-proof-validation.md). The checks
below passed under the same resource limits. The September 28
audit found that the earlier `-t0 Audit.lean` command checked axiom dependencies but
did not independently replay imported proof bodies. The compiled replacement passed
all 264 production modules; see the [current audit](../docs/audits/AUDIT_2026_09_28.md).

The local environment is Linux ARM64 with official Lean 4.19.0 (commit
`6caaee842e94`), Lake 5.0.0, Python 3.13.5 and Node.js 22.22.1.
The pinned mathlib, Duper and lean-auto revisions are recorded in
`lake-manifest.json`. No dependency revision changed during this development.

Proof checks run through `scripts/resource_limited_run.py`: a separate 2 GiB
process-tree scope, no swap, two cores' CPU quota and one Lean worker.
See the [full workflow log](../review/validation.txt) and
[independent kernel audit](../review/kernel.txt).

| Check | Result |
|---|---|
| `lake build` | Passed; all 264 library modules are in the umbrella |
| `lake env lean Audit.lean` | Passed; 11,404 safe library declarations, including private declarations by defining module |
| `python3 scripts/kernel_replay.py` | Passed; all 264 modules, 11,375 stored declaration entries, 11,319 unique names and 38,500 dependency checks with overlap |
| `lake env lean Catalog.lean` | Passed; 138 named proof/boundary references |
| `lake env lean tests/SemanticRegressions.lean` | Passed; 17 theorems, 55 safe regression declarations audited |
| `lake build Duper` and `tests/Automation.lean` | Passed; installed pinned Duper/lean-auto and audited a reconstructed proof |
| `tests/BoundaryRegressions.lean` | Passed; 7 boundary theorems and 24 safe declarations audited; hardware leakage, sealing and stateless scheduling |
| Checked tutorials | Passed; `docs/examples/Quota.lean` and `docs/examples/RetryPayment.lean`, including printed axiom dependencies |
| `tests/PipelineRegressions.lean` | Passed; disabled-service, malformed-action and off-path sequential-rationality regressions, with dependency audit |
| `scripts/dovetail.py check protocols/sealed-auction.json` | Passed; all 33 named requirements, typed assurance record and dependency closures checked |
| All discovered protocol manifests | Passed; 25 manifests, 428 named requirement checks (33 auction, 163 cross-domain, 8 concurrent, 2 protected-register, 24 reliable-broadcast, 9 broadcast integration, 23 combinatorial allocation, 11 private selection, 29 shared infrastructure, 24 fragment funding, 20 participatory budgeting, 17 stablecoin and 65 Bitcoin), recorded in `review/protocol-output.json` |
| `tests/test_pipeline_cli.py` | Passed; 33 checks, including v1/v2 compatibility, allow/ban policies, strict legacy rejection, hostile target syntax, forged/unfinished/wrong-typed records, and rejection of an unchecked proof body through a dependent theorem |
| `tests/AuctionRegressions.lean` | Passed; 12 theorem regressions, 28 safe declarations audited, including crashes, cache recovery, activation and platform-contract failures |
| `lake build auction-demo` and `tests/test_auction_demo.py` | Passed; 8 compiled executable checks covering settlement, ties, budget limits and invalid input |
| `lake build use-cases-demo` and `tests/test_use_cases_demo.py` | Passed; 13 compiled cross-domain protocol traces, including strategic manipulation and consensus forks |
| `tests/UseCaseRegressions.lean` | Passed; 8 semantic regression theorems, 9 safe declarations audited; Nash/dominance, prior support, mandatory participation, checkpoint validity and actual DSL execution |
| `tests/TheoryRegressions.lean` | Passed; 12 theorems, 33 safe declarations audited; independent assumptions, capability delegation/join rejection, negative-valuation participation and nonzero-delta adaptive privacy |
| `tests/ReliableBroadcastRegressions.lean` | Passed; local-inbox enforcement, invalid-payload rejection, actual DSL recovery, and a seven-party natural-payload instantiation; axiom audit passed |
| `lake build reliable-broadcast-demo` and `tests/test_reliable_broadcast.py` | Passed; 11 executable/policy checks, including equivocation recovery, duplicate flooding, a threshold fork, a relay-removal mutation and separate banned assumptions |
| `tests/FrontierRegressions.lean` | Passed; 8 semantic theorems and recursive dependency audit, covering local execution, session routing, countable payloads, durable recovery, generic bundle incentives and arbitrary adaptive clients |
| `lake build frontier-demo` and `tests/test_frontier.py` | Passed; 4 compiled-output checks, 3 policy acceptances and 6 independent premise rejections |
| `tests/CostSharingRegressions.lean` | Passed; 9 semantic theorems, 14 safe declarations audited, including arbitrary population/memory, correlated lotteries, internal transfers, free-service opt-out and indifferent participation |
| `lake build cost-sharing-demo` and `tests/test_cost_sharing.py` | Passed; 6 compiled scenarios, 1 policy acceptance and 3 independent premise rejections |
| `tests/FragmentFundingRegressions.lean` | Passed; 5 semantic theorems, all 11 safe declarations audited; arbitrary aliases, empty workloads, opt-out, nonvacuous packages and incomplete delivery |
| `tests/MultiUnitRegressions.lean` | Passed; 4 regression theorems, all 6 safe declarations audited; arbitrary adaptive fixed-range programs, nonconcave valuations, the strict half boundary and normalization failure |
| `lake build fragment-funding-demo` and `tests/test_fragment_funding.py` | Passed; 5 test methods, independent rational outcomes, 2,000 seeded attacks, 19,000 paired lotteries, 1 policy acceptance and 4 premise rejections |
| `tests/ParticipatoryBudgetingRegressions.lean` | Passed; 7 regression theorems and 19 safe declarations audited; silent clients, premature payment, invalid genesis, actual DSL duplicate transfers after a forgetful restart, and loss of FJR after premature approval-search termination |
| `lake build participatory-budgeting-demo` and `tests/test_participatory_budgeting.py` | Passed; 6 test methods, 502 small compiled elections compared with independent rational/score references and exhaustive group/bundle fairness checks, 2 larger scale cases, input rejection, actual ledgers/retries, 1 package acceptance and 2 independent premise rejections |
| `scripts/benchmark_participatory_budgeting.py` | Passed; 6 fixtures, 3 measurements each; 8×8 approval median 0.067 s versus 5.971 s at `904a7dc`; 1,000×100 unanimous approval median 13.341 s. Binary/fixture hashes and cross-check scope are in [the raw report](../review/budgeting-performance.json); these are local timings, not machine-time proofs |
| `protocols/participatory-budgeting.json` | Passed; 20 named requirements including arbitrary-size FJR/feasibility/exhaustiveness, approval EJR, a state-equivalent approval scan meter and 2m bound, the score proposal bound, one-voter knapsack optimality, adaptive-client safety, exact DSL progress and fairness/manipulation boundaries |
| `tests/StablecoinRegressions.lean` | Passed; 28 safe regression declarations audited, covering funded reserve operations, redemption conservation, the collateral frontier, a rational-run witness and the zero-demand boundary |
| `protocols/stablecoin.json` | Passed; 17 named requirements for the Terra abstraction, run witness, reserve-backed handler, minimum collateral theorem and conditional endogenous design |
| `tests/BitcoinRegressions.lean` | Passed; 54 named regression theorems and all 69 safe regression declarations audited |
| `tests/BitcoinScriptRegressions.lean` | Passed; 28 decoder/counting/context/primitive theorems and all 42 safe regression declarations audited |
| `lake build bitcoin-demo` and `tests/test_bitcoin.py` | Passed; independent SHA256/genesis vectors, mature conflicting spends and reorganization, two policy acceptances and two banned-premise rejections |
| `lake build bitcoin-wire-demo` and `tests/test_bitcoin_wire.py` | Passed; 120 Core transaction fixtures, 10 testnet block fixtures, independent hash/txid/witness checks and 14 malformed inputs |
| `lake env lean -t0 -j1 Audit.lean` | Historical axiom-audit pass; this command alone does not recheck imported proof bodies |
| `tests/test_bitcoin_script_primitives.py` | Passed; 25 independent hash-library vectors and 454 signed-magnitude number cases |
| `tests/BitcoinExecutionRegressions.lean` | Passed; 19 named execution/pruning/budget/SINGLE/authorization/number regressions and all 44 safe declarations audited |
| `tests/test_bitcoin_signatures.py` | Passed; 500 Core legacy sighashes, 19 BIP340 vectors, 48 OpenSSL ECDSA checks, 2 BIP143 examples and 7 BIP341 sighashes |
| `tests/test_bitcoin_script.py` | Passed; all 1,212 pinned Core Script acceptance/rejection scenarios; exact error codes are not compared |
| `tests/test_bitcoin_concrete.py` | Passed; 15 independently generated transaction cases through concrete Script/UTXO execution |
| `SecpPrimes` | Passed; closed primality proofs for the actual field and scalar moduli, reconstructed with bounded modular arithmetic in the kernel |
| Catalog regeneration | Matches the committed Lean and JSON catalog |
| `node stress/suite.js` | All 20 exploratory cases and composition checks match |
| `python3 stress/generate_certificates.py` | All 13 finite-certificate sources match |
| `python3 scripts/validate.py` | Passed; coverage/freshness/build/audit/automation/semantic/pipeline/CLI workflow |
| Allowed axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Unfinished proofs / additional logical axioms | None in audited declarations or dependencies |


The 428 requirement checks include common requirements instantiated in multiple
models; they are not 428 distinct abstract property definitions. The generated
[protocol catalog](../docs/reference/PROTOCOL_CATALOG.md) names them all. Typed assumption
policies are checked for ten v3 manifests. Fifteen manifests report
`not-audited` package coverage; their logical proof dependencies are still audited.

The [verification guide](../docs/audits/VERIFICATION.md) explains the audit mechanism,
maintained semantic regressions and limitations. Nonfatal build warnings concern
unused section instances and unnecessary tactic sequencing. Regression proofs
include both positive witnesses and failures of stronger candidate guarantees.
The teaching examples are outside the production umbrella and therefore outside
the production declaration count.

Bitcoin fixture agreement does not establish complete algorithm correspondence,
cryptographic authorization security, historical fidelity or network settlement.
The [Bitcoin audit](../docs/bitcoin/BITCOIN_AUDIT.md) and
[open obligations](../docs/bitcoin/BITCOIN_OPEN_OBLIGATIONS.md) state the remaining work.
The [multi-unit research target](../docs/research/MULTI_UNIT_AUCTIONS.md) is unresolved;
the proved lower bound is restricted to fixed-range optimization.

[Participatory budgeting](../docs/research/PARTICIPATORY_BUDGETING.md) implements a
known published allocation rule and a new formal settlement construction. Its
requirements were committed at `71962e4`, and implementation/proofs at `dd56372`.
The main theorems use arbitrary finite positive electorates and nonnegative
integer costs/scores. Search is expensive, submitted ballots are fixed, and
atomic durable operations remain the substrate. A proved profitable misreport
rules out strategyproofness. This is externally sourced specification work;
independent expert review, algorithmic novelty and institutional adoption have
not been established.

No successful remote x86_64 CI run has been established. See
[development](../docs/DEVELOPMENT.md) for reproduction and
[readiness](../docs/audits/READINESS.md) for the supported scope. Earlier validation
snapshots remain in Git; [review records](../review/README.md) identifies the archive.
