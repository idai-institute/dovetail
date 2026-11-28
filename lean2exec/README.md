# lean2exec: the verified `dovetail-auctions` executable

`lean2exec/` turns Dovetail's proved auction and market mechanisms into one terminal
program for Linux x86-64, `dovetail-auctions`. It also provides a signed, hashed
build and release pipeline, so anyone can check that a published executable was
built from the proved code.

- **The mechanism results** (winners, allocations, prices, payments, balances) are
  computed by the same Lean functions that the Dovetail theorems are about. Lean
  compiles them to C.
- **The interface** (menus, input parsing, printing) is written in Lean too and covered
  by the hashes, but it is not proved. It never computes results.

The requirements are in `writing-block.md`. The design and the step-by-step plan are
in `PLAN.md`. The record of every change is in `CHANGES.md`.

Contents:
- [Status](#status)
- [What we have](#what-we-have)
- [Quick start](#quick-start)
- [Tests](#tests)
- [Layout](#layout)
- [What we are going to do](#what-we-are-going-to-do)
- [Known limits](#known-limits)

## Status

| | |
| --- | --- |
| Plan | All 11 steps of `PLAN.md` are done (branch `x86-emanuele`). |
| Tests | The fast suite passes. The long tests passed when run separately: the tamper suite (27 checks) and the dry-run release (23 checks). `run_tests.sh --full` has not yet run start to finish in one go. Each of the 14 tamper cases in `PLAN.md` section 10 has a test. |
| Release | **None published yet.** No release key exists. The program reports release `unreleased`. |
| Reproducibility | Byte-identical rebuilds on one machine, at different paths and from scratch. Not yet checked on a second machine. |
| Platform | Linux x86-64 only. The executable depends only on glibc. |

## What we have

### The program

`dovetail-auctions` runs ten mechanisms:

| ID | Mechanism |
| --- | --- |
| `sealed` | Sealed-bid second-price auction on a durable server, with faults, crash and recovery |
| `vickrey` | Vickrey auction (critical price), 4 bidders |
| `procurement` | Reverse second-price auction, 3 suppliers |
| `sponsored` | Sponsored search, 3 advertisers, 2 slots, VCG payments; optional comparison with GSP |
| `combinatorial` | Combinatorial VCG, any number of bidders and items |
| `cost-sharing` | Moulin cost sharing, any number of participants and resources |
| `bandwidth` | Proportional-share bandwidth market, 2 clients |
| `public-project` | Clarke-pivot funding of a public project, 3 residents |
| `bilateral` | Fixed-price bilateral trade |
| `posted-price` | Posted-price exchange game |

It offers:
- an interactive mode;
- `list`, `info`, `guarantees`, `run` (with `--json` and `--input FILE`) and `provenance`;
- a `.desktop` launcher.

After each result, the program lists the guarantees that apply, with the names of the
theorems that prove them. `--mode online` is accepted but runs offline: there is no
networking code. `docs/USER_GUIDE.md` covers every mechanism, with worked examples that
the tests run against the program.

Mechanisms that are not computable as written (the general n-bidder second-price
auction, `FragmentFunding`, `MultiUnit`, `Groves`) are excluded. `PLAN.md` section 3
gives the reasons.

### Guarantee checks, on every build

`lake build` cannot produce the program without passing these checks:
- **Theorem names.** `Guarantees.lean` pairs each displayed guarantee with the name of
  its theorem. The build fails if a name does not exist.
- **The audit.** `AuditGuarantees.lean` fails the build in any of these cases:
  - a cited theorem, or the code the program runs, uses `sorry` or a non-standard
    axiom;
  - a theorem is not about code its mechanism runs;
  - the compiled code reaches an implementation outside Lean's core libraries;
  - the program reaches Dovetail code other than through the verified core.
- **The kernel re-check.** The verified build and the independent rebuild re-check the
  Dovetail and lean2exec modules with `leanchecker`.

### The verified build: `lake build verified`

`scripts/build_verified.py` is the official build of a release. It:
1. authenticates the signed release manifest, online or offline;
2. pins the release name;
3. checks the toolchain;
4. rebuilds from a fresh copy of the signed commit;
5. checks the sources, the prebuilt dependencies, the generated C files and the final
   executable hash against the manifest.

It writes `dist/dovetail-auctions` only if every check passes. On any failure, `dist/`
is left empty.

### The release pipeline

- **`scripts/release.sh`** is for the maintainer. It:
  - builds the program and writes the release manifest;
  - signs it with `ssh-keygen -Y sign`;
  - writes the plain-text verification files and a signed `SHA256SUMS`;
  - checks the result as a user would.

  It produces 16 files and uploads nothing.
- **`scripts/verify_release.sh`** is the independent check, using only bash, git,
  sha256sum and ssh-keygen. It:
  - checks the signature and the hashes;
  - checks the source tree of the release commit, or a clone with `--checkout`;
  - with `--build`, rebuilds the executable from source and compares its hash.
- **`verify-artifacts`** is a small Lean executable. It compares a manifest with
  `sha256sum` output, and that comparison is proved in Lean
  (`DovetailAuctions/Verify/Manifest.lean`).

### Documentation

| File | For |
| --- | --- |
| `docs/USER_GUIDE.md` | Users: every mechanism, its inputs, examples and guarantees |
| `docs/VERIFICATION.md` | Users and auditors: how to check a release, what is hashed, what you still have to trust |
| `docs/RELEASING.md` | The maintainer: the key, building, signing and publishing a release |
| `webapp/README.md` | The local web interface: unverified plumbing that runs the executable and shows its output |

## Quick start

Install [elan](https://github.com/leanprover/elan), then, from the repository root:

```sh
lake exe cache get        # prebuilt Mathlib (optional, much faster)
cd lean2exec
lake build                # builds the program and runs the guarantee audit
.lake/build/bin/dovetail-auctions list
.lake/build/bin/dovetail-auctions run vickrey --bids 3,2,0,0
```

On the shared development host, run every build through the resource limiter
(`python3 scripts/resource_limited_run.py -- …`), as `AGENTS.md` requires.

Once a release is published, users download it and check it as described in
`docs/VERIFICATION.md`.

## Tests

`tests/run_tests.sh` runs the suite, from `lean2exec/`.

| Command | Time | What it runs |
| --- | --- | --- |
| `tests/run_tests.sh` | about 1 min | build, audit regressions, verifier, manifest, verified-build and independent-verifier tests (the cases that fail before a build), user guide examples, web interface |
| `tests/run_tests.sh --full` | about 3 h | also the real builds: the tamper suite (`test_tamper.py`, about 70 min) and a full dry-run release with a test key (`test_dry_run.py`, about 90 min) |
| `tests/determinism.sh WORKDIR` | about 20 min | a second build from scratch must give identical artifacts (copies the 8 GB dependency cache, so not in `--full`) |

The header of `run_tests.sh` maps each of the 14 tamper cases to the test that covers
it. Test keys are generated at test time, outside the repository. No key or signed
manifest is ever committed.

The full suite pauses while the laptop sleeps, so keep it awake.

## Layout

```
lean2exec/
  README.md  PLAN.md  CHANGES.md  writing-block.md
  lakefile.lean  lean-toolchain  lake-manifest.json
  Main.lean  VerifyMain.lean  AuditGuarantees.lean
  DovetailAuctions/
    Core.lean          the verified core: the executed mechanism functions
    Guarantees.lean    displayed guarantees and their theorem names
    Release.lean       the release name
    Cli/               the interface (unverified)
    Verify/            the manifest comparison and its proofs; verify-artifacts
  scripts/             build_verified.py, release.sh, verify_release.sh, release_manifest.py,
                       authenticate_manifest.py, c_manifest.py, verification_files.py, closure.lean
  docs/                USER_GUIDE.md, VERIFICATION.md, RELEASING.md, examples/
  tests/               run_tests.sh and the tests it runs; determinism.sh
  packaging/           dovetail-auctions.desktop
  webapp/              local web interface (unverified)
```

`PLAN.md` section 6 describes each file.

## What we are going to do

In rough order:

1. **Publish the first real release.** This needs the maintainer:
   - create the release key and publish its fingerprint and `allowed_signers` line,
     outside the repository;
   - set the release name in `DovetailAuctions/Release.lean`;
   - run `release.sh` and the full test suite, then the official and independent
     builds;
   - tag the commit and upload the 16 files.

   `docs/RELEASING.md` gives every command.
2. **Check reproducibility on a second machine.** Run
   `verify_release.sh --build` on another computer and toolchain install, and confirm
   it produces the same executable hash.
3. **Add lean2exec to the repository CI.** Today, a renamed Dovetail theorem breaks
   lean2exec only when lean2exec itself is built.
4. **Add a general, computable second-price auction.** This means a computable version
   of `AuctionMechanism` for any number of bidders, with a proof that it equals the
   current definition. It is the natural first new mechanism.
5. **Prove more of the program:**
   - general proofs for the fixed-size mechanisms;
   - the command-line parsing.
6. **Narrow the trusted toolchain.** Hash clang and the linker separately, and find a
   way to detect a toolchain that misreports its version.
7. **Later:**
   - an online mode: networking, commit-reveal sealed bidding, authentication, TLS;
   - other platforms.

## Known limits

`docs/VERIFICATION.md` ("Trusted computing base and limitations") gives the full list.
In short:
- **Trusted, not proved:**
  - the Lean kernel and the Lean-to-C compiler;
  - clang and ld.lld;
  - the Lean runtime and the toolchain libraries;
  - glibc and the operating system;
  - SHA-256, Ed25519 and the release key.
- **Mathlib** is trusted by the SHA-256 of its prebuilt files. The kernel does not
  re-check it.
- **The interface is unproved:** menus, input parsing, printing and the few display
  values derived from proved results.
- **clang and the linker are not hashed separately.** They are covered by the
  toolchain check.
- **A fake toolchain that lies about its version** cannot be detected.
- **What the pipeline can do:** it makes tampering detectable. It cannot stop anyone
  from running modified software.
