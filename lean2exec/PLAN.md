# Plan: verified auction executable (`dovetail-auctions`) for Linux x86-64

Status: revision 4 (step 0 done, section 12a). Revision 2 followed an adversarial review (section 14).
Revision 3 records the user's confirmations of 2026-11-26 (section 1a). Approved
in content; no code has been written yet. Implementation starts only when the
user says so.
Branch: `x86-emanuele`, created from `origin/main` at `934e66d`.
Working folder: `lean2exec/`. The only files outside it that change are listed in
section 9.
Requirements: [`writing-block.md`](writing-block.md), narrowed by the decisions in
section 1.

## 1. Decisions already taken

| Topic | Decision |
| --- | --- |
| Target | One terminal executable for Linux x86-64: `dovetail-auctions`. |
| Verified part | The mechanism logic: existing Dovetail functions covered by Lean proofs, compiled to C by Lean. |
| Unverified part | A thin interface: argument parsing, prompts, printing and file reading. It is also written in Lean, compiled to C and covered by the hashes, but it has no proofs. It never computes results. Its only job is checking that inputs are in range, building the Lean input values, calling the mechanism functions and printing what they return. |
| Mechanisms | Every executable, proved auction or market mechanism in the library, with every input its Lean definition takes (section 3). |
| Modes | `offline`: one user enters everything. `online`: the option is accepted, prints that online mode is not available yet, and runs offline. There is no networking code. |
| Distribution | (a) Build from source and compare the executable's SHA-256 with the published value. (b) Download the binary and check it with `sha256sum`. Linux x86-64 only. |
| Self-check | The binary prints its release name, Lean version and its own SHA-256. The help text says this is a convenience, not a security check. |
| Signatures | OpenSSH signatures (`ssh-keygen -Y`). Test keys are generated at test time and never committed. No production key is created by us. |
| Proofs | No change to Dovetail definitions or proofs. No new module under `Dovetail/`. |

## 1a. Confirmed by the user (2026-11-26)

| # | Question | Answer |
| --- | --- | --- |
| 1 | The official `lake build verified` runs inside `lean2exec/`, not at the repository root | Accepted. No root `lakefile.lean` change. |
| 2 | One-line exclusion of `lean2exec/` in `scripts/dovetail.py` (`EXCLUDED_SOURCE_DIRECTORIES`) | Accepted. |
| 3 | Keep bilateral trade, posted price and public project | Keep all ten mechanisms. Every mechanism gets a working offline implementation and usage documentation (section 11). `--mode online` is accepted for every mechanism and runs the offline implementation. |
| 4 | Mathlib's prebuilt artifacts are trusted by SHA-256, not rebuilt or re-checked by the kernel | Accepted. Mathlib is treated as certified upstream; its hash check is enough. |

## 2. Working rules (as in the audit)

- One commit per step (section 8), each with a `lean2exec/CHANGES.md` entry: what
  changed, why, and how it was validated.
- Every Lean build or check runs through `python3 scripts/resource_limited_run.py -- …`
  (2 GiB, one Lean thread), one at a time. Sources are not edited while a build runs.
  C compilation in our scripts is sequential, so that parallel `clang` processes
  cannot exceed the memory limit.
- Every commit regenerates `source-manifest.sha256`.
- Any file changed outside `lean2exec/` is reported (section 9).
- Nothing is pushed and no pull request is opened without approval.

## 3. Mechanisms in scope

**Rule.** A mechanism is in scope when:
1. participants submit bids or values, and the mechanism chooses an allocation
   and payments;
2. the functions that compute the outcome are computable (no `noncomputable`,
   `Classical.choose` or real numbers);
3. there are Lean theorems about those same functions.

The executable calls exactly those functions. It also computes every displayed
balance with the Lean accounting functions the theorems cover. Constants fixed in
Lean are fixed in the executable.

| ID | Mechanism | Lean source | User inputs | Functions executed | Guarantees shown (theorem) |
| --- | --- | --- | --- | --- | --- |
| `sealed` | Sealed-bid second-price auction run on a durable server with crash recovery | `Examples/AuctionReports`, `Auction`, `AuctionServer`, `AuctionEnvironment`, `AuctionMechanismBridge` | **Per round (3 rounds) and per bidder (4):** `submit <request-id 0–1> <bid 0–3>`, `abstain`, `abort`, `malformed` or `silence`. **Per round:** a list of faults: aborted prepare (with its payload), crash, delay. Shortcut: `--bids 3,2,0,-` means everyone submits in round 0 with no faults. | `Server.session`, `Server.run`, `Server.crash`, `Server.recover`, `Server.replay`, `chooseWinner`, `price`, `reports`; balances from `snapshot.ledger` | truthful bidding is dominant (`truthful_report_dominant`); truthful bidder is never worse off (`truthful_report_ir`); price ≤ 3 (`price_bounded`); no bids, no sale (`no_participants_no_sale`); the server ledger stays consistent and conserves money (`replay_consistent`, `ledger_conservation`); faults do not change the result (`session_projects`, `interruptions_preserve`); crash and recovery preserve the state (`crash_preserves`, `recover_preserves`, `committed_survives_crash`); a retry cannot rewrite a bid (`admission_replay`); final after settlement (`settlement_final`); this 4-bidder version agrees with the general second-price specification (`winner_agreement`, `price_agreement`) |
| `vickrey` | Vickrey auction (critical-price form) | `Examples/Vickrey` | 4 bids, each 0–3 | `foldWinner`, `foldPrice` | the fast fold implementation equals the specification (`winner_eq_fold`, `price_eq_fold`); exactly one winner (`allocated_iff_winner`, `allocated_unique`); utility of the outcome (`utility_outcome`); truthful bidding is dominant and Nash (`dominant_truthful`, `truthful_nash`) |
| `procurement` | Reverse second-price auction: 3 suppliers, buyer's maximum price 4 | `UseCases/ProcurementCore` | 3 costs, each 0–4 or abstain | `settle`, `buyer`, `supplier` | truthful reporting is dominant (`report_dominance`, `dominant`); participation is safe (`participation`, `truthful_nonnegative`); the lowest cost wins (`efficient`); payment equals the critical threshold (`payment_threshold`); money total is 4 (`accounting_identity`) |
| `sponsored` | Sponsored search: 3 advertisers, 2 slots (click weights 2 and 1), VCG payments | `UseCases/SponsoredSearchCore` | 3 values, each 0–4 or abstain; `--compare-gsp` | `settle`, `wallet`, `platform`; `gspCharge` only for the comparison | truthful bidding is dominant (`local_dominance`, `dominant`); participation is safe (`participation`); feasible and welfare-maximising (`feasible`, `efficient`); money total is 24 (`accounting_identity`); charges are bounded (`charge_bounded`); the GSP comparison is shown with `GSP_not_truthful` |
| `combinatorial` | Combinatorial VCG (Clarke pivot): any number of bidders and items | `Mechanisms/Combinatorial/Allocation`, `VCG`, `Protocol`; preset from `Scenarios` | n bidders, m items, value bound B, allowed assignments (all, or an explicit list), a value 0–B for every bundle of every bidder, abstentions (JSON file); or `--preset scenario` | `settle` over `fullMenu` | truthful reporting is dominant (`dominant`, `dominant_truthful`, `bundle_truthfulness`); participation is safe (`participation`, `individual_rationality`); the allocation is feasible (`feasible`, `allocation_feasible`); it maximises welfare **among the allowed assignments** (`efficient`, `allocation_efficient`); no bidder is paid (`no_subsidy`); payments never exceed value (`charge_le_value`); escrow accounting and solvency (`escrow_accounting_identity`, `solvent`). All theorems are in `Dovetail.Mechanisms.Combinatorial`. |
| `cost-sharing` | Moulin cost sharing with equal-split resource costs (cross-monotone shares): any number of participants and resources | `Mechanisms/CostSharing/Core`, `Resources`, `Protocol`, `Scenarios` | n participants, m resources, which participant needs which resource, a nonnegative cost per resource, a bid bound, bids 0–bound or abstain (JSON file); or `--preset infrastructure` / `--preset subscription` | `Resources.rule`, `Rule.choose` on `reported`, `Rule.payment`, `Resources.totalCost` | group strategyproof (`group_strategyproof`, `strategyproof`, `dominant`); participation is safe (`participation`, `individually_rational`); the served set is the largest affordable one (`choose_affordable`, `greatest`); absent bidders are excluded (`abstention_excluded`); payments are bounded (`payment_bounded`); exact budget balance (`budget_balance`, `payment_balance`); escrow accounting (`escrow_accounting_identity`) |
| `bandwidth` | Proportional-share market: 2 clients, one bandwidth unit, valuation fixed at 3 | `UseCases/BandwidthMarket` | 2 bids, each 0–2 or abstain | `settle`, `share`, `wallet`, `demand` | recommended bid 1 is the unique pure Nash equilibrium (`recommended_nash`, `unique_pure_equilibrium`); capacity is respected (`capacity`, `no_negative_share`); money total is 4 (`accounting_identity`); participation in equilibrium (`equilibrium_participation`); the stated limit `bid_escalation_hurts` |
| `public-project` | Clarke-pivot funding of a public project costing 4: 3 residents | `UseCases/PublicProjectCore` | 3 values, each 0–4 or abstain | `settle`, `build`, `residents`, `subsidy`, `sponsor`, `operator` | truthful reporting is dominant (`report_dominance`, `dominant`); participation is safe (`participation`); build exactly when welfare-maximising (`efficient`); charges below 5 (`charge_bounded`); residents never pay more than the cost (`no_excess_tax`); money total is 16 (`funded_accounting_identity`) |
| `bilateral` | Fixed-price bilateral trade at price 2 | `UseCases/BilateralTrade` | buyer and seller values 0–4, or abstain | `trade`, `buyerMoney`, `sellerMoney`, `buyerItem`, `sellerItem` | truthful reporting is dominant (`local_dominance`, `dominant`); participation is safe (`participation`); trade only if both accept (`voluntary`); accounting (`accounting_identity`); stated limits (`midpoint_manipulable`, `inefficient`) |
| `posted-price` | Posted-price exchange game at price 2 | `Examples/PostedPrice` | buyer value and seller cost, 0–4 | `truthful`, `utility` | accepting exactly when profitable is dominant (`dominant`); individually rational (`individual_rational`); Nash (`truthful_nash`); stated limit (`gains_from_trade_missed`) |

**Excluded, and documented as excluded:**

| Mechanism | Reason |
| --- | --- |
| `AuctionMechanism`, the general n-bidder second-price auction | Uses `Classical.choose`. A computable version plus an equality proof is the natural next step (section 12). |
| `FragmentFunding` | Noncomputable; uses real numbers. |
| `MultiUnit/*` | A research question with real-valued valuations. |
| `Groves` | Symbolic, with no solver. |
| `RustAuction` | Verifies Rust code, not a Lean executable. |
| Non-market mechanisms | Housing, plurality, facility location and others. |

**Parameters.**
- `combinatorial` and `cost-sharing` are genuinely parameterized, and the proofs
  cover every size.
- The others have fixed sizes and constants: only bids and choices vary.
- Inputs outside the proved domain are rejected with a message giving the
  allowed range.
- The interface caps instance size only to bound run time. For `combinatorial`,
  the cap is (n+1)^m ≤ 50,000 assignments (measured in step 0: 4×5 takes 0.4 s,
  5×6 11 s, 6×6 39 s, 4×8 215 s). These caps are reported
  as resource limits, not proof limits.

## 4. User interface

```
dovetail-auctions                          # interactive: choose a mechanism, enter the inputs
dovetail-auctions list
dovetail-auctions info <mechanism>         # rules, inputs, guarantees with theorem names, limits
dovetail-auctions run <mechanism> [--name TEXT] [--mode offline|online] [--json]
                                  [--input FILE] [mechanism-specific inputs]
dovetail-auctions guarantees [<mechanism>]
dovetail-auctions provenance
dovetail-auctions --help | --version
```

- **`--name`:** a display label, also included in the JSON output.
- **`--mode online`:** prints `online mode is not available in this version;
  running offline`, then runs the same offline implementation for every
  mechanism (confirmed, section 1a). Default is `offline`.
- **`--input FILE`:** JSON input, available for every mechanism. It is required
  for `combinatorial` and for the full per-round form of `sealed`.
- **Output:** human-readable by default, with a "Proved in Lean" list and a "Not
  proved" footer. `--json` gives stable output, documented in the user guide.
- **Exit codes:** 0 success; 2 invalid input; 1 an internal consistency check
  failed (for example, the money total differs from the proved constant; this
  should never happen).
- **`provenance`:** prints the release name (from the committed file
  `DovetailAuctions/Release.lean`; replaced the `RELEASE` text file in step 4
  so that Lake rebuilds the binary when it changes), the Lean version (`Lean.versionString`) and the build
  configuration.
  - It hashes its own file by passing the path from `IO.appPath` to
    `/usr/bin/sha256sum`, called by absolute path. It does not use
    `/proc/self/exe`, which would resolve to `sha256sum` itself.
  - It prints the release URL to compare against.
  - The Dovetail commit is not built into the binary, because a commit cannot
    contain its own hash. The signed release manifest maps the release name to the
    commit.
- **Double-click:** a `.desktop` launcher with `Terminal=true` is provided.

```
$ dovetail-auctions run vickrey --name "Demo" --bids 3,2,0,0
Demo · Vickrey auction (4 bidders, bids 0–3) · offline
Winner: bidder 0 · price 2 (critical price)
Proved in Lean for this code:
  ✓ the computation equals the specification     Dovetail.Examples.Vickrey.winner_eq_fold, price_eq_fold
  ✓ truthful bidding is a dominant strategy      Dovetail.Examples.Vickrey.dominant_truthful
Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime, the OS.
```

## 5. How the guarantees stay honest

- **`Guarantees.lean`:** pairs each displayed sentence with a checked name literal
  (``` ``Dovetail.Examples.Vickrey.dominant_truthful ```). The build fails if a
  name does not exist.
- **`AuditGuarantees.lean`:** a small Lean program that uses `collectAxioms` on
  every cited theorem. It **fails** (nonzero exit) on `sorryAx` or on any axiom
  other than `propext`, `Classical.choice` and `Quot.sound`. It is part of the
  verified build.
- **`leanchecker`** (bundled with the toolchain) re-checks the Dovetail and
  `lean2exec` modules that contain the executed functions and the cited theorems.
- **`info` states each guarantee's scope.** The theorems are about the Lean
  functions; the binary runs the compiled C of those functions.

## 6. Layout

```
lean2exec/
  README.md  writing-block.md  PLAN.md  CHANGES.md
  lakefile.lean               package `dovetailAuctions`; `require dovetail from ".."`,
                              packagesDir := "../.lake/packages" (shares Mathlib)
  lean-toolchain  lake-manifest.json
  Main.lean
  DovetailAuctions/
    Core.lean                 facade: imports the mechanism modules, re-exports the executed functions
    Guarantees.lean           section 5
    Cli/*.lean                interface (unverified)
    Verify/Manifest.lean      pure manifest comparison and its proofs
    Verify/Cli.lean           `verify-artifacts` command line (`cliMain`)
  VerifyMain.lean             root of the `verify-artifacts` executable (step 7: a separate
                              root, because the audit imports both executables' code and
                              each root defines `main`)
  AuditGuarantees.lean
  scripts/
    closure.lean              lists the import closure of the executable (used by the manifest)
    c_manifest.py             deterministic artifact manifest
    build_verified.py         staged, verified build (section 7; `lake build verified`). Python
                              rather than shell: it parses the manifest and needs exact
                              control of the environment and of each command (step 9)
    verify_release.sh         independent verification: bash, git, sha256sum, ssh-keygen,
                              coreutils; --build rebuilds the executable (step 10)
    verification_files.py     the manifest as plain sha256sum-style text files, signed with
                              the other release files in SHA256SUMS (step 10)
    release.sh                maintainer: manifest, signature, self-check; prints the upload
                              command, never uploads (step 8)
    release_manifest.py       the release manifest: commit files + artifact manifest (step 8)
    authenticate_manifest.py  online/offline retrieval, ssh-keygen -Y verify, release pin (step 8)
  docs/USER_GUIDE.md  docs/VERIFICATION.md  docs/RELEASING.md
  tests/run_tests.sh          the suite: fast by default, --full adds the real builds (step 11);
                              no keys and no signed manifests committed; the user guide's
                              examples are the golden outputs (tests/test_user_guide.py)
  tests/test_tamper.py        tamper cases that need a build: forged cache .olean and C, wrong
                              executable hash (step 11)
  tests/test_dry_run.py       a release from start to finish with a test key and a loopback
                              server, as RELEASING.md and VERIFICATION.md describe it (step 11)
  tests/determinism.sh        fresh second build must give a byte-identical artifact manifest (step 6)
  tests/test_verify_artifacts.py  verifier tests; --real checks the current build's C files (step 7)
  tests/test_release_manifest.py  signing and authentication tests with test-time keys; --real
                              runs release.sh on this checkout (step 8)
  tests/test_build_verified.py    verified build: early failures on a clone; --full runs a real
                              verified build and a wrong-hash failure (step 9)
  tests/test_verify_release.py    independent verifier: failures on synthetic signed releases;
                              --full runs release.sh and verify_release.sh --build (step 10)
  .gitignore                  dist/ (verified build output)
  packaging/dovetail-auctions.desktop
  webapp/                     local web interface: UNVERIFIED plumbing (server.py runs the
                              executable; static/ renders its output); added on request after step 7
  webapp/single-machine/      multi-participant auctions on one computer: UNVERIFIED plumbing
                              (private bid links; the server runs the executable once all bids are
                              in); added on request after step 11
  webapp/lan-cloudflare/      the same server online through a Cloudflare quick tunnel, with a
                              host key, rate limit and expiry; UNVERIFIED plumbing
```

## 7. Verified build and release

**Release manifest** (JSON; the schema from `writing-block.md`, extended). It
contains:
- `release`, `dovetail_commit`
- `lean_githash` (the output of `lean --githash`)
- the SHA-256 of `lean-toolchain`, of both `lake-manifest.json` files and of both
  lakefiles
- the SHA-256 of `source-manifest.sha256`, and a complete list of every file in
  the commit with its SHA-256
- `dependency_artifacts`: the SHA-256 of every prebuilt Mathlib, Batteries and
  Duper `.olean` and `.c` file used
- `toolchain_libs`: the SHA-256 of the toolchain's static libraries and runtime
  that get linked
- `c_files[]` and `c_aggregate_sha256`: SHA-256 over the list of
  `path<NUL>sha256<LF>` lines, sorted, with stable relative paths
- `compile_commands`: the exact `clang` and link command lines
- `executable_sha256` for `linux-x86_64`; mandatory once step 0d shows the build is
  reproducible
- `manifest_tool_version`

The manifest is signed with
`ssh-keygen -Y sign -n dovetail-auctions-release`. It is never committed: it is
produced at release time and published as a release asset, so the circular
dependency with `source-manifest.sha256` cannot arise.

**Trust anchor.**
- The user supplies an `allowed_signers` file obtained independently. The key's
  fingerprint is published on the website and on GitHub, with
  `namespaces="dovetail-auctions-release"`.
- Verification runs
  `ssh-keygen -Y verify -f <allowed_signers> -I <principal> -n dovetail-auctions-release -s <sig>`.
- The user must name the expected release, to prevent rollback to an older
  signed manifest.
- A key file inside the repository is never accepted as the anchor.

**Retrieval.** This is unrelated to the auction option `--mode online`.
- Online: `curl` fetches
  `<configurable-base-url>/<release>/release-manifest.json` and its `.sig`. The
  release name is fixed, never "latest".
- Offline: the user supplies both files.
- Either way, the signature is checked first.

**`lake build verified`** runs from `lean2exec/` (see section 14, item 16). It is a
custom Lake target that calls `scripts/build_verified.py`, which stops at the first
failure:
1. Delete `lean2exec/dist/`. A failed build therefore never leaves an executable
   there. Lake's own `.lake/build/bin` outputs are documented as unverified.
2. Verify the manifest signature, the principal, the namespace and the expected
   release name.
3. **Pin the toolchain.**
   - Clear `LEAN_CC`, `CC`, `LEAN_PATH`, `LEAN_SYSROOT` and `ELAN_TOOLCHAIN`.
   - Resolve `lean --print-prefix` once and compare `<prefix>/bin/lean --githash`
     with the manifest.
   - From then on, call only the binaries under that prefix by absolute path
     (`lean`, `lake`, `clang`, `leanchecker`, `llvm-ar`).
4. **Fresh source tree.**
   - Extract the signed commit with `git archive` into a new `mktemp -d` directory
     with mode 0700.
   - Hash every file there and compare with the signed list in both directions,
     so any missing or extra file fails.
   - Untracked files, forged `.olean` files and stale build outputs in the working
     tree are never used.
5. **Dependencies.**
   - Hard-link or copy the prebuilt Mathlib, Batteries and Duper artifacts into
     the fresh tree, and check every file against `dependency_artifacts`.
   - These artifacts are authenticated, not rebuilt, and Mathlib is documented as
     a trusted dependency (see "Trust limits" below).
6. **Build and check the Lean code.**
   - Build Dovetail's needed modules and `lean2exec` from scratch in the fresh
     tree. This kernel-checks every Dovetail and `lean2exec` proof the executable
     depends on.
   - Run `AuditGuarantees` and `leanchecker`.
7. **Check the C.**
   - Compute the import closure with `closure.lean`.
   - Copy every C file it needs into a staging directory, hash the copies, and
     compare them with `c_files`. Any missing, extra or changed file fails.
8. **Compile and link.**
   - Compile and link only the staged copies, sequentially, with the recorded
     `compile_commands` and the pinned `clang`.
   - Check the toolchain libraries against `toolchain_libs`.
9. **Check and publish the binary.**
   - Hash the binary and compare it with `executable_sha256`.
   - Move it atomically to `lean2exec/dist/dovetail-auctions`, then print its path
     and hash.

**Trust limits.** `lake build verified` itself runs the repository's lakefile and
script under the toolchain named in the repository. If an attacker changed those,
this command cannot be trusted. That is exactly what the independent workflow
below is for, and `VERIFICATION.md` states it.

**Verifier (`verify-artifacts`).**
- A small Lean executable. It parses the manifest and `sha256sum` output and
  compares them, rejecting any missing, extra or mismatching file, version or
  configuration, with a clear message and a nonzero exit.
- The pure comparison has Lean proofs, for example "accepted implies identical
  file sets and digests". These proofs cover the comparison only; the hashes and
  the authenticity of the data come from the external tools and the signature.

**Independent verification.**
- The exact command sequence is published together with the key fingerprint
  (website and GitHub release notes). `VERIFICATION.md` and `verify_release.sh`
  are convenience copies, because the repository may be the thing that was
  attacked.
- The command sequence:
  1. `ssh-keygen -Y verify` the manifest.
  2. `git archive` the named commit and `sha256sum` every file against the signed
     list.
  3. Build with the pinned toolchain, checked with `lean --githash`.
  4. `sha256sum` the C files against `c_files`.
  5. Compile with the published commands.
  6. `sha256sum` the binary.
- A user who only downloads the binary runs `sha256sum dovetail-auctions` and
  compares the result with the signed manifest, or with the hash published on
  GitHub and the website.

**Audit of external code (requirement phase 1).** Step 0 lists every `@[extern]`
and `implemented_by` in the import closure. Everything outside the Lean core is
reported. Lean core's runtime primitives are part of the trusted base.

**Pinned external tools (requirement phase 2).** Minimum versions of `git`,
`sha256sum` (coreutils), `ssh-keygen` (OpenSSH ≥ 8.2 for `-Y`) and `curl` are
documented. Their versions are printed in the build log.

## 8. Steps (one commit each, except step 0)

0. **Feasibility checks (no commit). I report to you before step 1.**
   - a. Does the `lean2exec` package build with `require dovetail from ".."` and a
     shared `packagesDir`, without re-cloning or rebuilding Mathlib and without
     disturbing the root build? Fallback: one `lean_exe` stanza in the root
     lakefile, reported as a root change.
   - b. Do all ten mechanisms evaluate and compile? Fix the names left open in
     section 3 (cost-sharing rules and settlement, public-project names).
   - c. Build the existing `auction-demo` under the limiter. Measure time and
     memory, count the linked C files, and record Lake's exact `clang` and link
     commands.
   - d. Reproducibility: build twice in two different absolute directories and
     compare every C file and the binary. If they differ, find the cause and choose
     a documented fix: a fixed build path, `-ffile-prefix-map`, or a container.
     Never edit generated C.
   - e. Run the `@[extern]` / `implemented_by` audit.
   - f. Measure a full verified build in a fresh tree, to size the test suite.
1. **Package skeleton:** `lakefile.lean`, `lean-toolchain`, the lock file, an empty
   `Main.lean`, `CHANGES.md`, `RELEASE` (replaced by `DovetailAuctions/Release.lean`
   in step 4), and the `scripts/dovetail.py` exclusion
   (section 9).
2. **Verified core facade:** `Core.lean`, `Guarantees.lean`, `AuditGuarantees.lean`.
3. **Interface:** `list`, `info`, `guarantees`, `run` for all ten mechanisms,
   offline mode, the online placeholder, JSON output and input validation.
4. **Interactive mode, `provenance` and the `.desktop` launcher.**
5. **User documentation and tests:** `docs/USER_GUIDE.md` and golden-output tests
   for every mechanism. The golden tests include known cases from the Lean
   theorems, such as `GSP_not_truthful` and the `Scenarios` result.
6. **Artifact manifest:** `closure.lean`, `c_manifest.py`, and the determinism
   check (two builds give identical manifests).
7. **Verifier:** `verify-artifacts` and its proofs.
8. **Release manifest:** schema, signing and verification (keys generated at test
   time), online and offline retrieval.
9. **`lake build verified`:** `build_verified.py` (fresh tree, staged sequential
   compile, `dist/` handling).
10. **Independent verification and release docs:** `verify_release.sh`,
    `docs/VERIFICATION.md`, `docs/RELEASING.md`.
11. **Tamper test suite and dry run:** section 10, then a local test release from
    start to finish.

**Validation for every step:**
- the limited build of `lean2exec`, plus the step's own tests;
- the root checks that don't need Lean (`source_manifest.py --check`,
  `library.py --check`, the Python tests);
- from step 2 on, `AuditGuarantees`.

## 9. Files outside `lean2exec/`

| File | Change | Why |
| --- | --- | --- |
| `source-manifest.sha256` | regenerated every commit | root CI requirement |
| `scripts/dovetail.py` | add `'lean2exec'` to `EXCLUDED_SOURCE_DIRECTORIES` (one line) | otherwise every `.lean` change in `lean2exec/` makes `review/protocol-output.json` stale, and the documentation check fails |
| root `lakefile.lean` | only if step 0a fails: one `lean_exe` stanza | fallback |

`.gitignore` needs no change, because it already ignores every `.lake` directory.
`lean2exec/.gitignore` covers `dist/`. No file under `Dovetail/`, `tests/` or
`docs/` changes.

## 10. Tests (`tests/run_tests.sh`)

- **Isolation:** the tests run on copies of the repository in a scratch directory,
  never on the working tree.
- **Keys:** a test-only signing key is generated at the start with
  `ssh-keygen -N ''` in a temporary directory, and deleted at the end. Test
  manifests are generated and signed at test time. Nothing secret-shaped is ever
  committed, because the CI secret scanner checks all history.

| # | Case | Expected |
| --- | --- | --- |
| 1 | Clean commit, correct signed manifest | pass; executable in `dist/` |
| 2 | Changed mechanism implementation | fail at the file-list check |
| 3 | Changed theorem or proof file | fail at the file-list check |
| 4 | Changed generated C, in the staging copy and in the cache | fail at the C check |
| 5 | Changed `build_verified.py` or the verifier | the untouched published commands, run against the tampered tree, detect it |
| 6 | Wrong toolchain: edited `lean-toolchain`, or a fake `lean` first on `PATH` | fail at the `--githash` check |
| 7 | Changed `lake-manifest.json` | fail |
| 8 | Wrong reference hash (re-signed with a wrong value) | fail at the C or executable comparison |
| 9 | Invalid signature, untrusted key, wrong namespace, or an older release name | fail at the signature or release check |
| 10 | Missing or extra C file, or an extra source file | fail |
| 11 | Network unavailable | online retrieval fails; offline with valid files passes |
| 12 | Tamper after a successful build, then rebuild | fail; `dist/` is empty |
| 13 | Forged `.olean` or dependency artifact in the cache | fail at the dependency check, or the forgery is ignored by the fresh build |
| 14 | Valid build: golden outputs of all ten mechanisms match | pass |

**Cost:**
- Cases 2, 3, 5, 6, 7, 9 and 10 (source part) fail before any compilation, so they
  are cheap.
- Cases 1 and 14 share a full verified build; 4, 8, 10 (C part), 12 and 13 reuse
  its staged artifacts; 11 offline reuses its tree.
- Expect two to three full builds per suite run. Step 0f gives the real duration.

## 11. Documentation

- **`docs/USER_GUIDE.md`:** checking the downloaded binary; building it yourself;
  one section per mechanism, all ten (confirmed, section 1a): rules, every input
  and its range, the CLI form, the `--input` JSON form, a worked example with its
  exact output, the guarantees with theorem names, and limits. It also covers the
  `--mode` option (online currently runs offline), the JSON output format and exit
  codes. Every worked example is executed by the test suite, so the guide cannot
  drift from the binary.
- **`docs/VERIFICATION.md`:** covers everything `writing-block.md` phase 10 asks
  for. It states explicitly:
  - The trusted computing base: the Lean-to-C compiler, `clang` and `ld.lld`, the
    Lean runtime and toolchain libraries, Mathlib's prebuilt artifacts (checked by
    hash, not re-checked by the kernel), glibc and the kernel.
  - Source authentication and C authentication are separate checks, because
    different sources can produce identical C.
  - `lake build verified` trusts the repository's own lakefile and toolchain
    choice; only the independent workflow does not.
  - The pipeline makes tampering detectable; it cannot prevent anyone from running
    modified software.
- **`docs/RELEASING.md`:** creating and protecting the key; publishing the
  fingerprint and the command sequence; producing, signing and uploading the
  manifest and the binary.

## 12. Out of scope (later)

- Online networking, commit-reveal sealed bidding, authentication and TLS.
- A computable, general n-bidder second-price auction: a computable version of
  `AuctionMechanism` with an equality proof. This is the natural first extension.
- General proofs for the other fixed-size mechanisms.
- Platforms other than Linux x86-64.
- Publishing a real release (needs the maintainer's key and approval).
- Adding `lean2exec` to repository CI. Until then, a renamed Dovetail theorem breaks
  `lean2exec` silently, and it is caught only by its own build. I can propose a CI
  job separately if you want one.

## 12a. Step 0 results (2026-11-26/27, no commit)

| Check | Result |
| --- | --- |
| a. Separate package | `lean2exec/lakefile.lean` with `require dovetail from ".."` and `packagesDir := "../.lake/packages"` resolves without network, reuses the root build (6,174 jobs replayed) and leaves every dependency checkout unchanged. No root lakefile change is needed. |
| b. Mechanisms | All ten compile and run in a trial probe. `combinatorial` and `cost-sharing` work at sizes chosen at run time, including 0×0. Presets agree with their theorems (combinatorial payments `[0, 4, 4]`; cost-sharing served `{0, 1, 2}`). All cited names exist; open names settled in section 3. |
| c. `auction-demo` | 20 min, peak 1.33 GiB under the limiter. Links 3,099 objects (2,801 Mathlib, 132 Aesop, 74 Batteries, 41 Dovetail, 51 others) plus the toolchain libraries (`leanrt`, `Init`, `Std`, `Lean`, `Lake`, `leancpp`, static `gmp`, `uv`, `ssl`, `crypto`, `unwind`, `c++`). Binary 145 MB; dynamic dependencies are only glibc. Compile flags recorded: `clang -c … -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden --sysroot <toolchain> -nostdinc -O3 -DNDEBUG -DLEAN_EXPORTING`; link through `clang -fuse-ld=lld` with a response file. |
| d. Reproducibility | Byte-identical: (1) `auction-demo` rebuilt in a fresh `git archive` tree at another absolute path, same SHA-256 `2cad6d7f…0f80`, all 41 Dovetail C files identical; (2) 40 random dependency C files recompiled in other directories give identical objects (objects record only the file basename); (3) the probe built fully from scratch, all 3,130 objects recompiled at another path, gives the same SHA-256 `9cad5a65…9926` as the incremental build. No home path in any C file or binary; no build ID. No container or path normalisation is needed. |
| e. Extern audit | No `@[extern]`, `implemented_by` or `unsafe` in `Dovetail/` or `demos/`. Dependencies contain `implemented_by` in Batteries data structures and in metaprogramming (Aesop, ProofWidgets, Mathlib tactics), and `@[csimp]` replacements, which are kernel-proved equalities. The exact check, restricted to what the executable reaches, is done in Lean in step 2. Lean core `@[extern]` primitives are part of the trusted runtime. |
| f. Fresh full build | Awake time about 16 min (14 min CPU), peak 1.26 GiB: Dovetail closure rebuilt from source plus all 3,130 objects compiled sequentially. Wall clock was 872 min only because the laptop suspended from 17:00 to 07:17; suspend pauses the build safely. Planned budget per verified build: about 20 min plus `leanchecker`. |

## 13. Risks

| Risk | Mitigation |
| --- | --- |
| Thousands of Mathlib C files compiled sequentially under 2 GiB / 200% CPU are slow | Measured in steps 0c and 0f. Staged objects are reused within one test run only. |
| The binary is not byte-reproducible | Step 0d diagnoses it. Fallback: fixed path or container. The C and dependency manifests remain strong checks. |
| A shared packages directory, or the path dependency, confuses Lake | Fallback in step 0a. The verified build always uses a fresh tree. |
| A mechanism is not computable as written | Step 0b. It is documented as excluded; we never write an unproved re-implementation. |
| `combinatorial` inputs grow exponentially | Run-time caps, documented as resource limits. |
| Custom Lake target API changed in 4.34.1 | Fallback: `lake run verified`, documented as the official command. |
| A cited theorem is renamed upstream | The build fails, because the names are checked; not silent. |

## 14. Adversarial review log (revision 1 → 2)

An independent review of revision 1 found 2 blockers, 7 major issues and 7 minor
ones. Every finding was checked against the code and resolved as follows.

| # | Finding | Resolution |
| --- | --- | --- |
| 1 | `sha256sum /proc/self/exe` hashes `sha256sum` itself | `IO.appPath` and `/usr/bin/sha256sum` (section 4) |
| 2 | Committed test keys would fail CI's all-history secret scan (`.gitleaks.toml` `useDefault`; `secrets.yml` `--log-opts=--all`) | keys generated at test time, never committed (section 10) |
| 3 | `scripts/dovetail.py` fingerprints every `.lean` outside `audits/` and `experiments/`, making protocol evidence stale | one-line exclusion, reported (section 9) |
| 4 | Circular files: committed manifests, and a commit hash inside its own commit | manifests are release assets only; no commit hash inside the binary (sections 4 and 7) |
| 5 | "Checks every proof" was false: cached and forged `.olean` files | fresh `git archive` tree, Dovetail and `lean2exec` rebuilt from scratch, dependency artifacts checked by hash, `leanchecker`; Mathlib trust documented; test 13 |
| 6 | The toolchain check compared only a text file; elan resolves at use | `lean --githash`, prefix resolved once, absolute paths, cleared variables; test 6 with a fake `lean` |
| 7 | The independent verifier lives in the attacked repository; no check for extra files | published command sequence, test 5 with untouched commands, two-way file-list check |
| 8 | Missing mechanisms | rule stated; cost-sharing, public-project and posted-price added; `AuctionMechanism`, `FragmentFunding` and `RustAuction` added to the exclusions |
| 9 | Some theorems were about functions the binary did not run, and some names were wrong | balances come from the covered accounting functions; corrected citations (bridge theorems, `price_eq_fold`, `utility_outcome`, namespace, "among allowed assignments") |
| 10 | Not every input was exposed | full per-round `sealed` input; abstention for `bandwidth` |
| 11 | Bandwidth names missing | filled in |
| 12 | Theorem terms carry no runtime name; `#print axioms` cannot fail a build | checked name literals; `collectAxioms` with failure |
| 13 | Lake compiles with `clang` and `ccFlags`, not `leanc`; toolchain libraries linked; closure method missing; shared `packagesDir` | recorded `compile_commands`, `toolchain_libs`, `closure.lean`, `packagesDir` |
| 14 | Parallel `clang` processes could exceed 2 GiB; build cost underestimated | sequential compile; revised estimate; step 0f |
| 15 | `ssh-keygen -Y verify` needs `-I`; namespace restriction; rollback | full command, `namespaces=` and expected-release check |
| 16 | Requirements not covered: extern audit, pinned tools, command location, Lake `bin` outputs, CI, "every tracked file" wording | step 0e; tool versions; command runs in `lean2exec/` (a deviation from "repository root", accepted because all work stays in `lean2exec/`; a root alias would need a root lakefile change); `bin` outputs documented as unverified; CI listed as out of scope; the source manifest's 5 excluded files are covered by the separate full file list |
