# Validation record

Validated locally on 2026-09-21 on Linux ARM64 using official Lean 4.19.0
(commit `6caaee842e94`), Lake 5.0.0, Python 3.13.5 and Node.js 22.22.1.
The repository pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, Duper at
`0f56e6f6463c4d8d406de52cc69b29036e4bed7b`, and lean-auto at
`90d3e99954316c2add83341f528a2ab8d19d0a74`. All nine preexisting dependency revisions
remain unchanged.
The semantic repairs are documented in [SEMANTIC_REVIEW.md](docs/SEMANTIC_REVIEW.md).
The original archive remains in Git commit `5738ad3`; the pre-repair setup/docs snapshot
is `58e86c6`.

The current full workflow ran through `scripts/resource_limited_run.py`: a separate
2 GiB process-tree scope, no swap, two cores' CPU quota and one Lean worker.
See [the workflow output](review/multi-unit-validation.txt).

| Check | Result |
|---|---|
| `lake build` | Passed; all 243 library modules are in the umbrella |
| `lake env lean Audit.lean` | Passed; 10,276 safe library declarations, including private declarations by defining module |
| `lake env lean Catalog.lean` | Passed; 138 named proof/boundary references |
| `lake env lean tests/SemanticRegressions.lean` | Passed; 17 theorems, 55 safe regression declarations audited |
| `lake build Duper` and `tests/Automation.lean` | Passed; installed pinned Duper/lean-auto and audited a reconstructed proof |
| `tests/PipelineRegressions.lean` | Passed; disabled-service, malformed-action and off-path sequential-rationality regressions, with dependency audit |
| `scripts/dovetail.py check protocols/sealed-auction.json` | Passed; all 33 named requirements, typed assurance record and dependency closures checked |
| All discovered protocol manifests | Passed; 23 manifests, 385 named requirement checks (33 auction, 163 cross-domain, 8 concurrent, 2 protected-register, 24 reliable-broadcast, 9 broadcast integration, 23 combinatorial allocation, 11 private selection, 29 shared infrastructure, 24 fragment funding, 59 Bitcoin), recorded in `protocol-output.json` |
| `tests/test_pipeline_cli.py` | Passed; 31 checks, including v1/v2 compatibility, allow/ban policies, strict legacy rejection, dependency-key collision protection, hostile target syntax, and forged/unfinished/wrong-typed certificates, assurance and package records |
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
| `tests/BitcoinRegressions.lean` | Passed; 54 named regression theorems and all 69 safe regression declarations audited |
| `tests/BitcoinScriptRegressions.lean` | Passed; 28 decoder/counting/context/primitive theorems and all 42 safe regression declarations audited |
| `lake build bitcoin-demo` and `tests/test_bitcoin.py` | Passed; independent SHA256/genesis vectors, mature conflicting spends and reorganization, two policy acceptances and two banned-premise rejections |
| `lake build bitcoin-wire-demo` and `tests/test_bitcoin_wire.py` | Passed; 120 Core transaction fixtures, 10 testnet block fixtures, independent hash/txid/witness checks and 14 malformed inputs |
| `lake env lean -t0 -j1 Audit.lean` | Passed; all 10,276 safe declarations with imported-proof trust disabled; see `review/multi-unit-kernel.txt` |
| `tests/test_bitcoin_script_primitives.py` | Passed; 25 independent hash-library vectors and 454 signed-magnitude number cases |
| `tests/BitcoinExecutionRegressions.lean` | Passed; 10 named execution/pruning/budget/SINGLE regressions and recursive axiom audit |
| `tests/test_bitcoin_signatures.py` | Passed; 500 Core legacy sighashes, 19 BIP340 vectors, 48 OpenSSL ECDSA checks, 2 BIP143 examples and 7 BIP341 sighashes |
| `tests/test_bitcoin_script.py` | Passed; all 1,212 pinned Core Script acceptance/rejection scenarios; exact error codes are not compared |
| `tests/test_bitcoin_concrete.py` | Passed; 15 independently generated transaction cases through concrete Script/UTXO execution |
| `SecpPrimes` | Passed; closed primality proofs for the actual field and scalar moduli, reconstructed with bounded modular arithmetic in the kernel |
| Resource-limited runner | Passed; cgroup memory/swap/CPU limits read back and an oversized allocation failed within a small test scope |
| Catalog regeneration | Matches the committed Lean and JSON catalog |
| `node stress/suite.js` | All 20 exploratory cases and composition checks match |
| `python3 stress/generate_certificates.py` | All 13 finite-certificate sources match |
| `python3 scripts/validate.py` | Passed; coverage/freshness/build/audit/automation/semantic/pipeline/CLI workflow |
| Allowed axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Unfinished proofs / additional logical axioms | None in audited declarations or dependencies |

Nonfatal linter warnings concern unused section instances and unnecessary tactic
sequencing. The semantic regressions include negative witnesses for changed decisions,
effects after abort, unpublished blame, unrelated interim utilities, tied history events,
empty environment classes, active probing, unsolicited ownership transfer, and an
unissued handshake. Positive witnesses cover a legal sequential history, an issued
handshake, private tape retention, auction abstention and binding retry/abort semantics.
A stalling-service witness makes the auction's progress premise explicit. The pipeline
regressions additionally construct an assessment with a noncredible off-path continuation
and prove that it fails sequential equilibrium. The auction certificate includes an actual
three-round profitable collusion witness; winner/price disclosure is separately shown to
reveal information after settlement. The expanded auction proves full-lifetime transcript
simulation with permitted disclosure and connects it to a durable reference server.
Timed session executions discharge the admission premise of the net-cost incentive
bound. A positive-fee example proves that a losing bidder prefers abstention. The
structured assurance report distinguishes five external platform obligations from
established contracts and checked conditional arguments.

The thirteen earlier cross-domain examples include ten economic/game mechanisms, two
consensus protocols and randomized survey privacy. Their certificates distinguish
dominance, Nash behavior and prior-supported incentives, connect private-memory attacks
to actual execution utilities, and check concrete failure boundaries. Both consensus
cases connect persistent decisions to the original cross-time agreement definition.
The 385 requirement checks include common requirements instantiated in multiple models;
they are not 385 distinct abstract property definitions. See [the use-case guide](docs/USE_CASES.md).

Typed assumption policies are checked for nine manifests: the auction, theoretical protected
register, reliable broadcast, broadcast integration, combinatorial allocation, private
selection, shared infrastructure, fragment funding and Bitcoin. The other fourteen manifests report `not-audited` package coverage; their logical proof
dependencies are still audited. New library theorems include all-schedule concurrent
freshness, generalized Clarke truthfulness and quorum cross-time agreement, additive
adaptive approximate-DP composition and finite transcript budgets, and potential-based
Nash convergence. The routing manifest includes the concrete convergence instantiation.
See [the assumption audit](docs/ASSUMPTIONS.md) and [theory scope](docs/THEORY_EXTENSIONS.md).

The checked-in CI workflow has not yet been executed on the remote hosting service.
Its presence is not evidence of a successful x86_64 CI run. See
[local setup](docs/DEVELOPMENT.md#local-installation-on-the-assessment-machine) and
[readiness](docs/READINESS.md) for installation and remaining scope.

The audit recursively visits the dependencies of all safe declarations in the Dovetail
namespace. This includes helper definitions and theorems, with shared dependency
traversals memoized. Lean-generated unsafe compiler implementation stubs are not
logical declarations available to proofs and are excluded as audit roots. They are
not whitelisted as dependencies: any nonstandard axiom reached from a safe declaration
causes the audit to fail. No hand-written unsafe or partial definitions occur in the
Dovetail source.

The original 2026-09-14 build used the official Lean binaries and kernel without
modification. That execution environment exposes `/proc/self/exe` but restricts numeric process paths;
a local application-path compatibility shim redirected the current process's own
executable-path lookup to `/proc/self/exe`. It did not change Lean's logical code,
proof checking, or imported mathematics. Normal Linux installations do not need it.

The archive includes `audit-output.txt`, `build-output.txt`, `catalog-output.txt`,
`protocol-output.json`,
the exploratory results, and a SHA-256 manifest of Lean source, configuration,
scripts and documentation. These results apply to those sources and the stated dependency
versions. The assumptions and unproved implementation obligations are documented in
the README.


Finite decision proofs use `decide` or `decide +kernel`; no `native_decide` is used.
The latter option requests kernel reduction and does not introduce a native-code
correctness axiom. Small existing linter warnings about unused section instances or
unnecessary tactic sequencing are nonfatal; there are no proof holes.

A proof concerns the Lean model and its explicit premises. Passing the audit does not
establish that a physical TEE, a deployed blockchain, or a TLS library realizes an ideal
primitive. The remaining realization and generalization obligations are recorded in
`docs/STRESS_TESTS.md` and `docs/EXTENSIONS.md`.

## Earlier asynchronous reliable-broadcast snapshot

The 2026-09-20 validation run after the initial broadcast development is retained in
`review/reliable-broadcast-validation-output.txt`. It checks 163 production modules,
17 manifests and 230 named requirements. The new protocol has 14 production modules,
a 24-requirement v3 bundle, an executable attack/recovery demo and 11 compiled/policy
regressions. Its symbolic contract covers arbitrary membership and decidable payloads;
its fixed Boolean traces are supplementary witnesses. See
[the design and proof guide](docs/RELIABLE_BROADCAST.md).

That development strengthened the routine axiom audit to select declarations by defining module as well as public
namespace, closing the unused-private-declaration coverage gap found in the earlier
deep audit. All 6,866 safe library declarations in that snapshot passed, and the same audit passed
under `lake env lean -t0 -j2 Audit.lean`. The separate historical deep-audit workpapers
remain records of their earlier source snapshot.

## Earlier local execution, combinatorial allocation and private selection snapshot

The earlier complete run is retained in `review/frontier-validation-output.txt`; its
source snapshot has 189 production modules, 20 manifests and 273 named requirements.
The 26 added production modules prove local broadcast interpreter refinement, shared
transport and session composition, countable fair scheduling and durable recovery;
verified complementary-resource allocation and incentives; and exact private selection
with an enforced budget for arbitrary adaptive randomized DSL clients.

The certificates contain 9 broadcast-integration, 23 resource-allocation and 11
private-selection requirements. These include negative witnesses: coalition manipulation,
a greedy optimizer breaking truthfulness, a restricted allocation menu losing welfare,
and ticket-count disclosure violating every finite pure-DP bound. The compiled reference
demo exercises allocation/payment functions and exact ticket tables. It does not test
a physical network, disk persistence or an operating-system random generator.

The recursive audit and independent `-t0` kernel recheck passed for all 7,625 safe library
declarations in that snapshot. The new domain assumptions are typed predicates with explicit reference
witnesses and independently bannable packages; no domain correctness claim is introduced
as a logical axiom. Read the precise scopes in [broadcast](docs/RELIABLE_BROADCAST.md),
[resource allocation](docs/COMBINATORIAL_AUCTION.md), and
[private selection](docs/PRIVATE_SELECTION.md).

## Coalition-resistant shared infrastructure

At the shared-infrastructure checkpoint, complete validation was retained in
`review/cost-sharing-validation-output.txt`. It covered 197 production modules, 21 protocol manifests and 302 named requirements.
The independent kernel recheck with imported-proof trust disabled is retained in
`review/cost-sharing-kernel-output.txt`. Both recursive audits pass for all 7,850 safe
library declarations; no additional logical axioms or unfinished proofs are permitted.

The eight new production modules add executable cross-monotone cost sharing, a general
expected-payoff coalition theorem, an actual controller-execution bridge, overlapping
resource funding and a 29-requirement certificate. The main proof forbids all coalition
members weakly gaining with one strictly gaining at any fixed true value profile,
including arbitrarily correlated randomized private-memory attacks. A stronger theorem
for coalitions contained in the truthful served set rules out aggregate gains even with
balanced internal transfers. Independent-provision resistance is proved separately.

Nine Lean semantic regression theorems, with all 14 safe regression declarations audited,
cover symbolic large populations, arbitrary controller memory, infinite sample spaces,
transferable beneficiary coalitions, empty populations, free-service opt-out and equality
at the affordability threshold. Eight Python test methods perform six compiled scenario
checks, one package-policy acceptance and three independently banned premise rejections.

The checked negative witnesses cover unrestricted bribery, ex-ante type insurance,
welfare loss, malicious withdrawal and premature elimination-loop termination. Exact
funding and incentive proofs concern the theoretical public-resource and payoff model;
no external resource service or real-money adapter is inferred from these checks.
See [the protocol and proof guide](docs/SHARED_INFRASTRUCTURE.md).


## Bitcoin consensus extension

The complete workflow passed for the implementation at `eee3a15`, with all 210
production modules, 22 manifests and 332 requirements. The new Bitcoin certificate
checks 30 requirements. The output is retained in
[review/bitcoin-full-validation.txt](review/bitcoin-full-validation.txt).
Both the normal recursive axiom audit and the independent kernel recheck with
imported-proof trust disabled pass for **8,558 safe declarations**; see
[review/bitcoin-kernel-output.txt](review/bitcoin-kernel-output.txt).

The thirteen added production modules implement normalized Bitcoin transaction,
UTXO, subsidy, target/retarget, block replay, fork-choice, DSL node and adversarial
delivery models, concrete SHA256d/serialization/Merkle/witness/weight operations,
and a separate probabilistic mining experiment. The kernel recomputes SHA256(empty),
the real genesis header hash and its successful proof of work. A global supply
bound follows from transaction accounting and the exact height-indexed subsidy
schedule; it is not an assumed invariant or an unconstrained budget.

The 37 named Bitcoin regression theorems cover Core target vectors, money and
maturity boundaries, repeated/invalid inputs, absolute and relative locks,
BIP34 height bytes, MTP, CompactSize and unexpected witness data. All 46 safe
regression declarations are recursively audited. The compiled test independently
compares SHA padding and genesis serialization/hashing with Python hashlib and
checks 100 accepted blocks followed by conflicting spends and a valid reorganization.
The node and IID-race deployment contracts each pass with their package and fail
when their own premise is banned.

These results do not establish complete Bitcoin Core equivalence, signature/script
validity, exact historical UTXO behavior, network common prefix, or mining economics.
The IID race is not yet connected to the node/network model. Read the
[Bitcoin guide](docs/BITCOIN.md) and [rule/proof audit](docs/BITCOIN_AUDIT.md) for the
exact scope and missing components. All deployment assumptions are typed predicates;
no additional logical axiom, unfinished proof or native-decision axiom is introduced.

The final documentation indexes were regenerated from the current verified reports
and checked against their Lean input fingerprint. The final documentation commit
changes no Lean implementation or proof.

## Bitcoin continuation: bytes, burns and infinite events

The implementation checkpoint `1021db9` follows separate commits `082e862`
(burn accounting) and `502372c` (wire decoding). Complete validation covers
**213 production modules, 22 manifests and 342 requirements**, including the
40-requirement Bitcoin bundle. Both the recursive audit and independent kernel
recheck pass for **8,700 safe production declarations**. Evidence is retained in
[the full workflow](review/bitcoin-continuation-validation.txt) and
[the kernel recheck](review/bitcoin-continuation-kernel.txt).

The UTXO now prunes leading-OP_RETURN and oversized-script outputs, preserves
original output indexes and proves exact accounting with burned value separate
from fees. The existing global supply theorem applies to this pruned ledger.

The wire parser handles headers, transactions and blocks with canonical sizes,
amount bounds, witness rules, resource bounds, complete consumption and checked
re-encoding. A bounded little-endian inverse and generic header parsing roundtrip
are proved independently of the re-encoding guard. All adaptive clients of the
byte-level DSL preserve the global supply cap. Independent tests pass 120 Core
transaction fixtures, 10 testnet blocks, txid/witness cases and 14 malformed inputs.
These checks concern bytes and hashes, not Script authorization or mainnet acceptance
of the testnet fixtures. All 49 named Lean regressions and their 59 safe declarations
pass the recursive logical dependency audit.

The new `InfiniteEvents` foundation proves finite-prefix PMF agreement with the
actual infinite path measure and a generic bound for eventual absorbing events.
`InfiniteRace` uses it to bound the ever-catchup event by `(q/(1-q))^z`, with lower
bound `q^z`, under the isolated IID race law. Its endpoint and finite hitting laws
are proved equal to the original PMF. No external endpoint-only contract is used
to infer a full infinite-path claim. Full Script/sighash/signature validation,
contextual sigop counting, historical fidelity, general parser completeness and
mining/network refinement remain explicit gaps.

The generated catalogs and checksum manifest are refreshed from this complete
validation. No Lean dependency or toolchain revision changed.


## Bitcoin contextual sigop accounting

The implementation checkpoint `594181b` replaces the arbitrary sigop counter with
concrete instruction decoding and legacy/P2SH/witness-v0 accounting. The counting
semantics is proved independent of fuel exhaustion, and its UTXO views are proved
to match actual accepted transaction transitions. Every accepted block enforces
the concrete 80,000-unit limit. Pinned mainnet Script-flag exceptions are explicit.

Complete validation passes for **215 production modules, 22 manifests and 345
requirements**, including **43 Bitcoin requirements**. The normal audit and the
independent kernel recheck both pass for **8,881 safe production declarations**.
See [full validation](review/bitcoin-sigops-validation.txt) and
[the kernel recheck](review/bitcoin-sigops-kernel.txt). The new 22 regression
theorems cover pushed opcode bytes, malformed pushes, Core counting examples,
native/wrapped witness scripts, historical flags and same-block dependent spends;
all 36 safe regression declarations pass the recursive dependency audit.

Full Script/signature validation and Taproot execution budgets remain open, as do
parser completeness, historical replay fidelity, connected mining/network security,
mining economics and operational node refinement. The [detailed explanation](docs/BITCOIN_OPEN_OBLIGATIONS.md)
distinguishes these missing obligations from the proved certificate. No dependency,
logical axiom, toolchain revision or external premise was added by this increment.


## Bitcoin parser completeness and Script primitives

The complete workflow now passes for **218 production modules, 22 manifests,
352 requirements (50 Bitcoin), and 9,049 safe production declarations**. The
parser-completeness increment proves general transaction/block prefix roundtrips,
encoding injectivity under representability bounds, and equality of structured
and serialized submissions. The current increment adds signed-magnitude Script
numbers with magnitude/input-range proofs, arbitrary-length negative-zero
behavior, and executable SHA-1/RIPEMD-160/HASH160 with output-width proofs.

The updated Script regression suite passes 28 theorems and recursively audits
42 safe declarations. Independent runtime checks compare 25 hash inputs across
padding boundaries with Python's hash library and check 454 number representations
using independent integer conversions. Existing Bitcoin regressions pass 54
named theorems and audit 69 safe declarations. No dependency revision, additional
logical axiom, cryptographic-hardness premise or consensus Script callback
replacement was introduced. Full signed-number inversion and all-input external
algorithm correspondence remain open, as do complete Script/signature execution,
historical consensus, connected network-security proofs, mining incentives and
operational node refinement.

The earlier secp256k1 primality attempts did not finish compilation and are
preserved explicitly as **unverified experiments**, outside production imports
and proof counts. Terminal OOM failures during those attempts motivated the
resource-limited runner; its controlled failure check is recorded in
[build-resource-limits.txt](review/build-resource-limits.txt).

The independent kernel recheck also passed for all 9,049 safe declarations
with imported-proof trust disabled; see [its output](review/bitcoin-primitives-kernel.txt).


## Concrete Bitcoin Script/signature checkpoint

The full workflow and independent imported-proof kernel recheck pass for **225
production modules, 22 manifests, 359 named requirement checks (57 Bitcoin), and
9,520 safe production declarations**. Evidence:
[workflow](review/bitcoin-concrete-validation.txt),
[kernel recheck](review/bitcoin-concrete-kernel.txt), and
[source review](review/bitcoin-script-semantic-review.md).

Concrete legacy/P2SH/SegWit/Taproot execution and ECDSA/Schnorr verification now
reach the actual pre-spend UTXO and candidate-block historical flags. New proofs
establish fuel-free execution equivalence, stack bounds, semantic soundness of
UTXO pruning, correct modular exponentiation, and recognized-key tapscript
verification with exact signature-budget consumption. The byte-level monetary
invariant is explicitly instantiated with the concrete realization.

The independent fixtures above run through the same compiled definitions. The
preimage API was corrected for legacy SINGLE's constant-digest branch; a symbolic
regression proves that the wrapper returns constant one and the helper returns
no hashing message. This does not assert mathematical nonexistence of SHA256d
preimages. Earlier sections retain their checkpoint counts and limitations as
historical records; current unresolved obligations are in
[the Bitcoin gap guide](docs/BITCOIN_OPEN_OBLIGATIONS.md).

All checks used the 2 GiB process-tree limit with swap disabled. The isolated
primality-certificate reconstruction remains outside this production checkpoint.


## Final bounded primality checkpoint

The full workflow and independent imported-proof kernel recheck now pass for
**227 production modules, 22 manifests, 361 named requirement checks (59 Bitcoin),
and 9,798 safe production declarations**. The new production facts are
`Secp256k1.p_prime` and `Secp256k1.n_prime`. They use the proved tail-recursive
`ModularCertificate.powerFuel` evaluator to reconstruct Lucas/Pratt certificates
without ordinary-power normalization or native-decision trust.

Evidence: [complete workflow](review/bitcoin-primes-validation.txt),
[full kernel recheck](review/bitcoin-primes-kernel.txt),
[standalone certificate reconstruction](review/bitcoin-bounded-primes-kernel.txt),
and [resource-limit readback](review/bitcoin-final-resource-limits.txt).
The earlier 225-module Script checkpoint remains recorded above. No module,
proof or external premise is silently substituted into that historical evidence.

Both original expensive certificate sources remain archived outside production;
their bounded replacements are now established results. Primality of the scalar
modulus does not prove curve cardinality or generator order. Group-operation
correspondence, cryptographic security, historical exceptions, connected mining/
network guarantees, incentives and operational refinement remain open. The timed
work stops with a verified checkpoint, not completion of the full Bitcoin goal.


## Fragment-funding research checkpoint

The implementation checkpoint `a6904b3` passes the full bounded workflow for **237 production modules, 23 manifests,
385 requirement checks and 10,070 safe library declarations**. Evidence is in
[the full workflow](review/fragment-funding-validation.txt). The new eight modules
provide executable full-or-half resource pricing, physical owner utilities across
alias populations, deterministic and expected coalition proofs, actual controller
execution, checked boundaries, and a 24-requirement v3 certificate.

The expected theorem permits arbitrary correlated PMFs over alias counts, ownership,
fragments and bids at a fixed true value profile. It derives the affordable union
of complete or paying owners; no premise assumes coalition resistance. Four typed
deployment contracts are independently bannable and have a joint split-workload
witness. Invented demands and side transfers have checked failure cases.

The per-resource scalar rule is known prior work, and novelty of the complementary
workload composition has not been established. The theorem restricts aliases to
fragments of fixed workloads and excludes transfers, resale and physical realization.
See [the research and proof guide](docs/research/FRAGMENT_FUNDING.md). No dependency
revision or additional logical axiom was introduced.

The additional kernel recheck with imported-proof trust disabled also passes for
all **10,070 safe production declarations**; see
[its output](review/fragment-funding-kernel.txt). Both complete checks ran under
the 2 GiB process-tree cap with swap disabled. The documentation indexes and
source checksums were refreshed after validation; no proof source changed afterward.

## Multi-unit auction research checkpoint

**The unrestricted better-than-half deterministic DSIC problem remains unsolved.**
`BetterThanHalfExists` is a proposition definition, not an axiom or a theorem.
The new development establishes the known fixed-range obstruction using a direct
adaptive value-query proof, its uniform polynomial-budget impossibility consequence,
a truthful two-bidder half-welfare baseline, and a normalization counterexample.
The fixed-range premise is explicit; no theorem derives it from arbitrary DSIC.
See [the research guide](docs/research/MULTI_UNIT_AUCTIONS.md) for the exact target,
source literature, proofs, unsuccessful approaches and remaining mathematical gap.

The complete workflow passed with **243 production modules, 23 manifests,
385 requirement checks and 10,276 safe library declarations**. The new research
development has no manifest asserting a solution to the open question.
All new modules are explicitly imported by the audited umbrella. The four new
regression theorems and their six safe declarations also passed the dependency audit.

Evidence:

- [Full workflow](review/multi-unit-validation.txt), from
  `python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py`.
- [Kernel recheck](review/multi-unit-kernel.txt), from
  `python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 Audit.lean`.
- Generated documentation indexes were refreshed and passed
  `python3 scripts/documentation.py --check` against the current proof-input fingerprint.

Both proof checks used the 2 GiB process-tree cap, disabled swap and one Lean worker.
No extra logical axiom or unfinished production proof was introduced. The only allowed
axioms remain `propext`, `Classical.choice` and `Quot.sound`. No Lean dependency revision
changed. Source checksums were refreshed after the final documentation update.
