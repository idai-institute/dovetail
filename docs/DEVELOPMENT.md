# Development and reproducibility

## Required tools

- Git and network access for the pinned Lake dependencies.
- [elan](https://github.com/leanprover/elan), which selects Lean from `lean-toolchain`.
  Lean includes Lake; do not install a separate Lake package.
- Python 3 and Node.js for the library validation workflow. Its scripts use only their
  standard libraries: no pip, npm, virtual environment, or JavaScript package install
  is needed. Python 3.13.5 and Node.js 22.22.1 were used for the September 2026 check;
  minimum supported versions have not been established.
- A C/C++ compiler and `make` for proof-automation dependencies when prebuilt artifacts
  are unavailable (for example, `build-essential` on Ubuntu).
- `curl` and archive utilities for downloading the toolchain and dependency cache.

Allow several GB of persistent free space for Lean, mathlib, and compiled artifacts.
An editor is optional; the Lean 4 extension for VS Code can use the pinned toolchain.
Lint, the [documentation site](#documentation-site) and the
[exchange](../exchange/README.md#quick-start) have their own additional dependencies.

With elan installed and its `bin` directory on `PATH`, run from the repository root:

```sh
elan toolchain install leanprover/lean4:v4.34.1
lean --version
lake exe cache get
lake build Duper
python3 scripts/validate.py
```

`lake exe cache get` downloads the pinned dependency sources and precompiled mathlib
artifacts. Retain `lake-manifest.json`; do not run `lake update` as a routine setup step,
because dependency changes should be intentional and reviewed. If only the proof
library is needed, `lake build` suffices after cache installation. The full validator
also checks umbrella coverage and catalog regeneration, then runs exploration, certificate
comparison, the library axiom audit, the reference catalog, audited semantic and boundary
regressions, and both checked tutorials.
It stops on the first failure and overwrites the three `review/*-output.txt` logs and `review/protocol-output.json`
when their corresponding stages run. A successful build alone does not run the audit
or catalog, and does not check that generated sources match their inputs.

## Repository map

| Location | Purpose |
|---|---|
| `Dovetail.lean` | Umbrella import for the entire library, including examples |
| `Dovetail/Core.lean`, `Channels.lean`, `Temporal.lean` | Arenas, communication, temporal semantics |
| `Dovetail/Properties/` | Property specifications; definitions alone are not protocol proofs |
| `Dovetail/Primitives/` | Ideal primitive contracts and refinement interfaces |
| `Dovetail/Examples/` | Worked proofs, finite certificates, and counterexamples |
| `Dovetail/Examples/UseCases/`, `protocols/use-cases/` | Thirteen operational cross-domain examples and manifests |
| `Dovetail/Mechanisms/`, `Dovetail/Consensus/` | Shared mechanism execution/incentive/privacy bridges and quorum interpreters |
| `demos/UseCasesDemo.lean` | Executable cross-domain reference traces and attack witnesses |
| `Dovetail/Protocol/Async/`, `Dovetail/Consensus/ReliableBroadcast/` | Asynchronous execution/fairness foundations and symbolic Byzantine broadcast |
| `demos/ReliableBroadcastDemo.lean` | Executable equivocation recovery, duplicate-flood and fault-bound witnesses |
| `demos/DiningCryptographersDemo.lean` | Executable three-party round, simultaneity and biased-coin witnesses, and masked aggregation with a dropout |
| `demos/MarketMakerDemo.lean` | Executable sandwich and oracle attack on the exact pool and on the pool that rounds, the whole-number output formula, and deployments that each break one premise |
| `demos/CommitRevealDemo.lean` | Executable beacon round over three outputs: revealing against withholding at the target, installations whose commitments leak, do not bind, or whose deposit is not collected, and the rule that drops a withholder and runs the round again, with one rerun and with two |
| `demos/TransactionFeeDemo.lean` | Executable block of the fee mechanism with three users: honest bids, the prescribed block, gains and the producer's margins, on the specified installation, on installations whose base fee is kept or whose bids do not bind, and with demand above the capacity |
| `demos/SelfishMiningDemo.lean` | Executable three-discovery play over all sixteen combinations of draws with exact expected excess, deployments that each break one premise on the draws, and a simulation of the patient pool with explicit seeds |
| `demos/TimelockSwapDemo.lean` | Executable hashed timelock locks on request lists: the swap's outcomes on the sample locks, and locks under different hashes, deadlines the wrong way round and a secret the participant can find; and the rational payoffs of the plan with walking away against completing at a lower rate with a collateral and a pledge |
| `demos/SchellingOracleDemo.lean` | Executable vote of five voters: a voter's pay when all agree and when it alone switches to the briber's target, on the certified oracle and on installations with a larger stake, an uncollected stake or an unpaid bribe, and honest votes by mistaken voters |
| `demos/ThresholdSharingDemo.lean` | Executable Shamir dealing among five shareholders over seven elements: shares, reconstruction from three and from five, what two and three shareholders can tell about the secret, and a changed share, zero coefficients, a zero point and equal points |
| `demos/AccountableConsensusDemo.lean` | Executable reading of the two slashing conditions on tables of votes for four validators: agreement, a fork, a forged vote, evidence withheld and stake withdrawn |
| `demos/RandomisedAgreementDemo.lean` | Executable round of agreement among four processes on tables of proposals: decisions and the bits held for each value of the coin, with lost proposals, two processes that do not follow, and one process that keeps the followers split, sides with the majority or leaves the round to the coin |
| `Audit.lean` | Module-origin and dependency-closure axiom audit, including private declarations |
| `Catalog.lean`, `stress/coverage.json` | Generated navigation and checked theorem references |
| `stress/suite.js`, `stress/results.json` | Supplementary exploration and recorded results |
| `stress/graphs.json` | Input graphs for the 13 finite certificate files |
| `scripts/validate.py` | Combined validation entry point |
| `scripts/dovetail.py`, `protocols/` | Agent-authored verification manifests and certificate checker |
| `Dovetail/Protocol/` | Typed programs, network execution, composition, refinement, costs and verification bundles |

For a focused edit, run `lake env lean Dovetail/Path/Module.lean` after building its
imports. Before committing proof changes, run the full validator. Keep public modules
reachable from `Dovetail.lean` so the umbrella build and audit cover them. The audit
allows only `propext`, `Classical.choice`, and `Quot.sound`; it is not a review of whether
a theorem's premises faithfully model a real implementation.

## Generated artifacts

Documentation has a separate, inexpensive validation path:

```sh
python3 scripts/documentation.py --check
python3 scripts/resource_limited_run.py -- lake env lean docs/examples/Quota.lean
python3 scripts/resource_limited_run.py -- lake env lean docs/examples/RetryPayment.lean
```

Run `python3 scripts/documentation.py` to regenerate the module index and complete
protocol catalog. The catalog refuses a stale Lean-input fingerprint; when proofs
change, refresh the full validation reports first. The tutorials are outside the
production umbrella. Full validation checks both, including their printed axiom
dependencies; the focused commands above are useful while editing them.
The [presentation build instructions](../presentations/README.md) describe the
pinned Typst compiler, PDF source, notes and rendering checks.

Certificate generation defaults to comparison without writes:

```sh
python3 stress/generate_certificates.py
```

After deliberately changing the graph inputs or generator, regenerate and validate:

```sh
python3 stress/generate_certificates.py --write
python3 scripts/validate.py
```

`stress/graphs.json` is a checked-in input; `stress/suite.js` does not regenerate it.
JavaScript graph flags are untrusted: Lean checks certificates against its own
successor functions and safety predicates.

The named-reference catalog is maintained through `ROWS` in `scripts/make_catalog.py`:

```sh
python3 scripts/make_catalog.py
lake env lean Catalog.lean
```

This overwrites `Catalog.lean` and `stress/coverage.json`, using `stress/results.json`
for exploration metadata. The full validator regenerates the catalog in a temporary directory and checks it
against the committed files before elaborating the references. Review `git diff` after regeneration. To intentionally update exploration
results, write `node stress/suite.js > stress/results.json`, inspect the changes, then
regenerate the catalog and run full validation. Never accept changed results solely
because regeneration succeeded.

Current complete workflow and independent kernel logs live at
`review/validation.txt` and `review/kernel.txt`; see
[review records](../review/README.md) for reproduction commands and Git archives.
Superseded experiments and intermediate logs should remain in Git history rather
than accumulate alongside current evidence. Preserve useful boundary witnesses
as maintained regressions before removing their old audit copies.

## Lint and contributor checks

Read the [coding rules and commit checklist](../AGENTS.md#coding-rules) before making
a change. Stage new files so the linter and source inventory include them. Install
the linters pinned in [the lint workflow](../.github/workflows/lint.yml), then run:

```sh
python3 tests/test_lint.py
python3 scripts/lint.py --require-tools
```

Every new public Lean theorem needs a docstring. `lint-baseline.txt` contains older
undocumented theorems; entries may be removed but never added. After documenting a
theorem, `python3 scripts/lint.py --write-baseline` removes stale entries and refuses
to add exemptions. Normal lint compares the baseline with `HEAD`. To check a branch
against an up-to-date base, fetch it and pass `--baseline-ref origin/main`.
CI compares against the PR base commit or the previous commit on a push, so committing
a new exemption does not make it pass.

## Documentation site

`mkdocs.yml` builds a website that mounts this `docs/` tree, unchanged, under a
Developers section, beside user-facing pages in `website/content/`. When you add a
page here, list it in the `nav` of `mkdocs.yml`; `mkdocs build --strict` fails on
pages missing from navigation, broken relative links and missing anchors. The site
toolchain has separate Python dependencies and does not invoke Lean. Build it with
`python3 website/build_site.py --out ../dovetail-site`; see
[`website/README.md`](../website/README.md). Keep the output outside the checkout:
the explorer copies Lean source files, which would otherwise enter the proof-input
fingerprint and make existing verification reports appear stale.

## Source checksums

`source-manifest.sha256` records the tracked source snapshot, excluding itself
and generated validation reports. Stage intended new files, then regenerate and
check it with:

```sh
python3 scripts/source_manifest.py --write
python3 scripts/source_manifest.py --check
```

The checker compares the complete tracked inventory as well as file contents,
so a newly added module cannot silently be omitted from the manifest. CI checks
it before building. Regeneration records a snapshot; it does not validate proofs.

These hashes detect snapshot changes; they are not signatures or independent proof
of correctness. Git preserves the original imported manifest and validation evidence.

## Local installation on the assessment machine

On 2026-09-20, the root filesystem had only about 2 GB free. Dependencies were placed
on the existing persistent data volume at
`/mnt/HC_Volume_106408095/ax/dovetail-deps/`:

- `elan/toolchains/leanprover--lean4---v4.19.0` contains the official ARM64 toolchain.
  `~/.elan/toolchains/leanprover--lean4---v4.19.0` is a symlink to that directory.
- The repository's ignored `.lake` symlink points to the volume's `lake` directory,
  holding dependency checkouts and build artifacts.
- The normal mathlib download cache remains under `~/.cache/mathlib`.

Ordinary `lean`, `lake`, and validation commands work without environment overrides.
The existing Lean 4.29.1 installation and global default were left in place; this
repository then selected 4.19.0 through `lean-toolchain`. The volume must remain mounted.
These paths are machine-specific and are not requirements for other checkouts.


## API maintenance

The API is experimental. Prefer a direct API over backward-compatibility aliases
or shims. Semantic repairs may intentionally rename or strengthen predicates and
change their parameters; migrate callers to the documented contracts. Record API
changes in `CHANGELOG.md`, add counterexample-based regressions for semantic defects,
and run the full validator before committing. Keep `docs/ORIGINAL_FORMALIZATION.md`
as the primary design reference and document bounded-model assumptions explicitly.

Two GitHub Actions workflows run on Ubuntu x86_64 with Python 3.13 and Node 22. The
**Core** workflow (`.github/workflows/core.yml`) runs on every push to `main` and every
pull request: it checks the source manifest, builds the library, runs the axiom audit,
checks library references and instantiates request-template fixtures
(`scripts/validate.py --core`). The **Validate** workflow (`.github/workflows/validate.yml`)
runs the complete `scripts/validate.py`, including every regression, demo, CLI test and the
whole-library kernel replay; it takes hours. It runs weekly and on `v*` tags, and can
also be started by hand (`gh workflow run validate.yml --ref <branch>`). Both workflows
upload [source-bound evidence](reference/VALIDATION_EVIDENCE.md), including failed
attempts, under names containing the commit, run ID and attempt. A workflow must run on the hosting service before its
remote-platform result can be claimed. Other
platforms and older Python/Node versions have no support claim. Before release, inspect
the coverage/readiness documents, refresh the source manifest, and retain validation
logs. First-party code and documentation are dual-licensed under MIT OR Apache-2.0;
see [licensing and third-party notices](../LICENSING.md).

## Installed Lean libraries

The lockfile pins mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612` (v4.34.1), Duper
to `9e09cd05fd541d6cef4c485882b7978d32c7e0a3` (v4.34.1) and its lean-auto dependency to
`6b2774cde4d1cb7ac4d48ac61c34e950e0588d69` (v4.34.1). Duper is the reason the toolchain
stays on Lean 4.34.1: it has no release for a newer Lean yet.
Run `lake build Duper`, then `lake env lean tests/Automation.lean` for the checked smoke test.

Import `Duper` and use `by duper [*]` to include the local hypotheses, or provide a small
explicit list of lemmas. The proof is reconstructed in Lean and audited like other proofs.
Plain `by duper` only uses the target in this version. The core library does not import
Duper automatically; authors opt in where automation helps. Full validation builds it
and audits a generated proof. No external SMT solver is required for the supplied workflow.
The existing mathlib dependency includes `omega`, `linarith`, `nlinarith`, `aesop`,
`simp`, finite enumeration, probability kernels and disintegration libraries.

`python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only --json` writes its report
to standard output. Verification builds the selected module and the precompiled
`dovetail-audit` backend. The backend loads the selected `.olean` as data with persistent
extensions disabled, checks declaration types and transitive axioms, structurally
decodes normalized metadata, and kernel-replays the selected declarations and their
Dovetail dependencies. It does not elaborate target-controlled audit source or run
target module initializers. `inspect` omits proof-body replay, reports `inspected`
rather than `verified`, and is used by the full validator only after a source-identical
whole-library replay. CLI regression tests briefly create deliberately invalid fixture
modules, confirm rejection, and verify that module-defined command macros and
delaborators cannot forge output or hide a banned dependency, then remove the sources.
Lake artifacts stay in ignored `.lake`. The `model_assumptions` prose remains descriptive metadata; v3 additionally reports
proof-connected packages and conditional-premise policy coverage. Review the
exact Lean requirement statements and [pipeline guide](reference/PROTOCOL_PIPELINE.md).


## Auction reference executable and structured reports

`lake exe auction-demo [bid0 bid1 bid2 bid3]` builds and runs the four-bidder reference
service. Without arguments it uses `3 2 0 0`. The first native build compiles imported
mathlib C objects and can take substantially longer and more disk space than a Lean-only
build; subsequent runs use the cache. `lake env lean --run demos/AuctionDemo.lean 3 2 0 0` is
an interpreter alternative. Both execute simulated durable storage, not a disk backend.

The full validator builds this executable and runs `tests/test_auction_demo.py`, plus
`tests/AuctionRegressions.lean`. CLI rejection tests temporarily create and then remove
`Dovetail/CliRejectionFixture.lean`; they check forged and unfinished assurance records
as well as certificates. V2 manifests require a typed `assurance` declaration. Its data
summary is structurally decoded by the audit backend and reported independently
of author-written assumption descriptions. Read [AUCTION_PIPELINE.md](guides/AUCTION_PIPELINE.md)
for contract semantics and the five remaining physical-platform obligations.


## Adding a cross-domain use case

Keep heavy finite rule proofs in a separate `*Core.lean` module when certificate or
metadata changes would otherwise rerun them. `Mechanisms/FiniteReports.dominance_three`
normalizes away the bidder's overwritten report, preserving all deviations while
reducing redundant enumeration. Prefer structural proofs for larger domains; kernel
normalization of deeply nested state updates can be expensive even on small domains.
Do not replace kernel evidence with `native_decide` to hide that cost.

The full validator recursively checks `protocols/**/*.json`. The CLI returns the actual
Lean requirement names in a structured list and reports their count. `lake exe
use-cases-demo` emits one JSON object containing thirteen executable fixtures, including
strategic deviations and consensus forks; `tests/test_use_cases_demo.py` checks it.

The consensus finite-support invariant bridge is `Protocol/CoalitionSafety`.
`Consensus/QuorumCoalitions.AllCoalitionsAgree` explicitly couples the attacker's identity
set to the configured equivocating identities. Changing the fault configuration changes
the honest vote guards; it must not be treated as only a reporting label.


V3 manifests additionally name an `AssumptionAudit` linked to their assurance. CLI tests
cover allowances, bans, unknown names, strict legacy rejection, and forged/unfinished
package records. `tests/TheoryRegressions.lean` checks semantic separation of hardware
properties, response versus integrity, actual delegation/join behavior, the sign premise
for Groves participation, and nonzero-delta adaptive privacy. Its safe declarations have
an independent recursive axiom audit. Read [ASSUMPTIONS.md](reference/ASSUMPTIONS.md) and
[THEORY_EXTENSIONS.md](theory/THEORY_EXTENSIONS.md) before extending these APIs.

## Combinatorial allocation and private selection

`lake exe frontier-demo` evaluates the verified allocation/payment functions and exact
sampler ticket counts. It prints a truthful allocation, a profitable coalition, a greedy
solver counterexample, and neighboring-database sampling tables. It is a deterministic
reference demonstration, not an OS-randomness test or a physical auction server.

The new manifests are `combinatorial-auction.json`, `private-selection.json`, and
`reliable-broadcast-integration.json`. `tests/FrontierRegressions.lean` checks generic
instantiations and execution boundaries, with a recursive axiom audit. `tests/test_frontier.py`
checks compiled outputs and acceptance/rejection of independently bannable contracts.
They are included in `scripts/validate.py` along with all existing tests.

No additional dependency was needed: the installed pinned mathlib supplies the finite
sums, normalized PMFs, exponentials/logarithms and list/finset lemmas used in the new
symbolic proofs. Existing Lean, mathlib, Duper and lean-auto revisions remain unchanged.

## Coalition-resistant cost sharing

`lake exe cost-sharing-demo` computes shared-resource payments and five semantic
boundaries using the verified rational-arithmetic definitions. The reusable modules are
`Mechanisms/CostSharing/` and `Mechanisms/CoalitionResistance.lean`. The latter transports
correlated report-law proofs to actual private-memory coalition executions; deterministic
group strategyproofness alone is not an adequate premise for that bridge.

`tests/CostSharingRegressions.lean` checks nine semantic cases with recursive axiom
inspection, including a 101-participant/37-resource symbolic instantiation, infinite
sample spaces, empty populations, zero-cost opt-out and indifferent participants.
`tests/test_cost_sharing.py` checks six compiled scenarios, one policy acceptance and
three independent premise rejections. The full validator includes both suites, the fifth
compiled demo and the automatically discovered `shared-infrastructure.json` manifest.
No new dependency or toolchain change is needed.

## Fragment-funding research example

`demos/FragmentFundingDemo.lean` executes full-or-half resource prices and reports physical
owner charges and utilities, including losses on incomplete fragments. Its guide is
[fragment funding](research/FRAGMENT_FUNDING.md). Five Lean regression theorems check
unbounded alias populations, zero-resource value accounting, opt-out, nonvacuous
assumptions and incomplete delivery; all eleven safe regression declarations are
audited. Five Python test methods compare compiled results with independent rational
arithmetic, exercise seeded fragment attacks and paired lotteries, and check one
policy acceptance plus four premise rejections. The full validator includes both
suites, `fragment-funding-demo` and the automatically discovered v3 manifest.
No additional dependency or logical axiom is required.

## Bitcoin validation and wire fixtures

The [Bitcoin guide](bitcoin/BITCOIN.md) describes the partial consensus verifier, byte-level
DSL and probability proofs. `lake exe bitcoin-demo` runs hashing, maturity and
conflicting-spend/reorganization scenarios. `lake build bitcoin-wire-demo` builds
a JSON fixture driver; `python3 tests/test_bitcoin_wire.py` sends it the pinned Core
fixtures and independently constructed malformed encodings. Fixture provenance
and the upstream MIT license are in `tests/fixtures/bitcoin/`.

`tests/BitcoinRegressions.lean` checks 54 named boundary cases and recursively
audits all 69 safe regression declarations. The bundle checks 70 properties. The additional mining regressions check finite
query coverage, rejected candidates, selective delivery and competing tied tips.
Both Bitcoin demos, the wire/node suites, and `tests/test_bitcoin_script_primitives.py`
are part of `scripts/validate.py`. The latter checks Script hash and number
operations; it does not claim complete Script validation.
The new `InfiniteEvents.lean` foundation relates finite-prefix PMFs to infinite
path events. Existing Lean/mathlib dependencies suffice; no toolchain revision,
new logical axiom or Bitcoin daemon is required.

## Build resource limits

On a Linux host with cgroup v2 and a systemd user manager, run proof work through
`python3 scripts/resource_limited_run.py -- COMMAND ...`. For example:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py
python3 scripts/resource_limited_run.py -- python3 scripts/lean_run.py -t0 Audit.lean
python3 scripts/resource_limited_run.py -- lake build dovetail-audit
python3 scripts/resource_limited_run.py -- python3 scripts/kernel_replay.py
```

`scripts/lean_run.py` resolves the current project's complete Lake environment,
then replaces itself with the pinned Lean frontend using one worker thread.
Releasing Lake first leaves more of the process-tree budget for Lean. The helper
does not enforce limits; keep the outer resource limiter for local proof work.
The core validator and runtime audit tests use this launcher.

The default scope has `MemoryMax=2048M`, `MemorySwapMax=0`, and `CPUQuota=200%`.
Nested wrapper calls reuse an enclosing Dovetail scope when its memory, swap
and CPU limits satisfy the requested ceilings. They share one process-tree
budget. A stricter or unverifiable nested request fails closed; configure the
limits on the outermost invocation. For the exchange toolkit, keep
`PXC_LEAN_MEMORY_MIB` and `PXC_LEAN_CPU_PERCENT` consistent with that outer limit.
`Audit.lean` checks logical-axiom dependencies; `scripts/kernel_replay.py` also
replays production declarations and their dependencies into fresh kernels.
Replay children inherit the outer process-tree limit; the portable replay script
does not create nested systemd scopes on CI runners.
The replay runs several modules at once. It picks the number of parallel jobs
from the machine: usable CPUs and available memory, both reduced by any enclosing
cgroup limit. Each job is budgeted at 1.25 GiB of private memory on top of about
3 GiB of shared, memory-mapped `.olean` files. Inside the default 2 GiB scope this
gives one job, so behaviour under the wrapper is unchanged. `--jobs N` or
`DOVETAIL_REPLAY_JOBS=N` overrides the choice. The first line of the replay log
records the job count and why it was chosen; module results are always reported
in module order.
The wrapper sets `LEAN_NUM_THREADS=1` and preserves the calling environment and
working directory. The memory budget covers the complete process tree, including
Lake, Lean and any compiler subprocesses. Run one build invocation at a time.
A memory-limit failure is a failed check, never evidence that a proof passed.
The wrapper refuses an unconstrained fallback if scope creation fails. This
optional host tool requires Linux/systemd with cgroup v2; the formal library remains portable.

`--memory-mib` and `--cpu-percent` explicitly override the limits; do not raise
them automatically after a failed proof. The wrapper does not limit disk writes
or claim to isolate arbitrary untrusted programs. Leave disk headroom for build
artifacts and logs, and keep expensive, unverified certificate experiments out
of the production umbrella until they have passed within the resource budget.

For deployment integration tests, choose a disposable, disk-backed pytest
`--basetemp` directory. The tests retain independent executable copies for each
participant. On hosts where `/tmp` is a RAM-backed filesystem, those copies
consume the same memory budget as the proof worker. Moving test artifacts to
disk preserves the 2 GiB limit; do not treat a larger memory allowance as the
default fix. Pytest clears the selected base directory, so never point it at
existing node homes or evidence you need to retain.

On 2026-09-21, terminal scopes recorded out-of-memory failures at 14:19 and 14:57
UTC with 9.3 GiB memory peaks during secp256k1 certificate attempts. The root disk
also had less than 0.5 GiB available and the 4 GiB swap area was almost full.
Subsequent proof work on this host uses the capped scope above. No system memory,
swap, terminal, or unrelated-process configuration was changed.


### Concrete Bitcoin spending checks

The full validator also runs `tests/BitcoinExecutionRegressions.lean`,
`tests/test_bitcoin_signatures.py`, `tests/test_bitcoin_script.py`, and
`tests/test_bitcoin_concrete.py`. These check fuel-free instruction semantics,
pruning and budget boundaries, pinned Core/BIP signature fixtures, all pinned
Core Script acceptance scenarios, and independently signed spends through the
concrete UTXO realization. Run them inside the resource-limited wrapper above.
Normal tests use the frozen fixtures and Python's standard library. The optional
`tests/fixtures/bitcoin/generate_concrete_spends.py` regenerator uses the already
installed cryptography/OpenSSL library; it is not part of normal validation.

`Concrete.primitives` and `Concrete.submitBytes` are the concrete realization and
byte-level node entry point. The JSON demo's `apply-transaction` mode accepts a
serialized transaction and an input-ordered `spent` array of `{value, script}`
objects (optional coin `height`/`coinbase`), plus spending `height`/`time`. It returns
acceptance, fees, remaining balance, burned value and rejection of repeated spending.
This fixture mode supplies a UTXO context; it does not claim historical block validity.


## Meaning of public properties

A public property should match the standard meaning used by its callers. State
which variant is intended when terminology is overloaded, and cite a primary
specification for substantive changes. Check an execution bridge as well as the
abstract predicate; a definition alone does not certify a protocol. Positive
examples and discriminating counterexamples should exercise the intended promise.
Remove superseded names, migrate production callers, and update named certificate
requirements, tests, catalogs
and user-facing evidence labels together. Do not turn missing implementation or
deployment evidence into an unconditional model claim.


## Library metadata

Follow the [contribution workflow and semantic review criteria](LIBRARY_CONTRIBUTIONS.md)
when adding entries or changing their claims. CI records command logs, input
fingerprints and separate verification statuses using
[`--evidence-dir`](reference/VALIDATION_EVIDENCE.md); local edited-source runs are
explicitly distinguished from clean commit-bound evidence.

`library/entries/` contains separate records for properties, proofs, primitives
and protocol templates. Edit the JSON sources, then run:

```sh
python3 scripts/library.py
python3 scripts/library.py --check
```

The generator checks paths, umbrella coverage, names, related-entry IDs and
review metadata, and writes `docs/LIBRARY.md` and `tests/LibraryReferences.lean`.
Certified templates must contain the exact current protocol manifest, including
its assumptions and scope notes; changing a copy without its source fails validation.
Literal Dovetail imports in template source files must resolve to audited modules.
Incomplete templates live under `library/proposals/` until their dependencies and
concrete instances are checked; a legacy `validated` flag cannot substitute for that.
Core validation elaborates the reference file after the production axiom audit.
It checks declaration identity and defining modules, not correspondence between
prose and a theorem's meaning. Old machine-check receipts retain their original
commit/toolchain under `historical_checks` and are displayed with unverified provenance.
The legacy `check` field stays `unchecked`; current results belong to CI evidence
for an exact source snapshot, rather than a self-reported catalog flag.
Reference checks also do not validate a parameterized template instance. Core
and full validation instantiate every active request template's concrete fixture and
checks its candidate against the sealed specification in
`tests/test_library_templates.py`. Those fixtures do not establish correctness
for arbitrary future parameters. Human review is separate.
