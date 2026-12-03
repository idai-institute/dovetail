# lean2exec: the verified `dovetail-auctions` executable

`lean2exec/` turns Dovetail's proved auction and market mechanisms into one terminal
program for Linux x86-64 and AArch64, `dovetail-auctions`. It also provides a signed, hashed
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
- [The executable we built, and how to check yours](#the-executable-we-built-and-how-to-check-yours)
- [What we have](#what-we-have)
- [Quick start](#quick-start)
- [Tests](#tests)
- [Layout](#layout)
- [What we are going to do](#what-we-are-going-to-do)
- [Known limits](#known-limits)

## Status

| | |
| --- | --- |
| Plan | All 11 steps of `PLAN.md` are implemented. |
| Tests | The fast suite passes on the reviewed AArch64 build. The original x86-64 implementation recorded separate passes for the tamper suite (27 checks) and dry-run release (23 checks); those results do not validate later changes. Run the full suite before publishing a release. Each of the 14 tamper cases in `PLAN.md` section 10 has a test. |
| CI | `.github/workflows/lean2exec.yml` builds the package, runs the fast suite and checks the real C manifest when the library or package changes. |
| Release | **None published yet.** No release key exists. The program reports release `unreleased`. The hashes of the executable we built are below. |
| Reproducibility | The original x86-64 build was reproduced at different paths and from scratch on one machine. Cross-machine reproducibility remains unverified; comparisons require the same architecture and toolchain. |
| Platform | Linux x86-64 and AArch64. The manifest records the architecture of the actual ELF executable. The executable depends only on glibc. |

## The executable we built, and how to check yours

The executable is not published yet. The hashes in this section are a historical
x86-64 reference for the exact commit below. They are not expected to match another
commit or an AArch64 build. For a current build, generate and verify its release
manifest as described in [VERIFICATION.md](docs/VERIFICATION.md).

These are the hashes of the `dovetail-auctions` we built. It was built from commit
`2cf72b83951ee2fdc424fe1a3dd0bc909f2a4ab4` (branch `x86-emanuele`), with Lean 4.34.1
(toolchain commit `5045d0056413266e57c625dcd7c365b10e377c52`). It is 145,512,600 bytes
and reports release `unreleased`.

```text
SHA-256   08e4e39a347b9f9685597bb2d34aefedd951595fd2fd4beecfc401f75de38b78
SHA-512   6dd863c132b7c703122054ea307eeb83dfe4c8b0f0c2511d34040028a85949412d3b91bde72d56a2f4c644f011c4039aeccbc07da6e0514aefd620442862f711
SHA3-512  9367b280826da05975121cc1914ba7c242296e0a5d8c3b3939af9ef4920c1c05f01eb284c4af5f1aeb09edda7cdb89bf1cdaff535def245a49ede6916210fe49
```

SHA-512 and SHA3-512 come from two different designs, so a forged file would have to
break both.

**To check.** You need Linux x86-64, git, coreutils, OpenSSL and
[elan](https://github.com/leanprover/elan). elan installs the Lean version that
`lean-toolchain` names. The build takes about 30 minutes and about 2 GiB of memory.

1. Get the exact commit:

   ```sh
   git clone https://github.com/idai-institute/dovetail.git
   cd dovetail
   git checkout 2cf72b83951ee2fdc424fe1a3dd0bc909f2a4ab4
   ```

2. Download Mathlib's prebuilt files, then build:

   ```sh
   lake exe cache get
   cd lean2exec
   lake build
   ```

3. Compare. Each command must print `OK`:

   ```sh
   cd .lake/build/bin
   echo "08e4e39a347b9f9685597bb2d34aefedd951595fd2fd4beecfc401f75de38b78  dovetail-auctions" | sha256sum -c --strict
   echo "6dd863c132b7c703122054ea307eeb83dfe4c8b0f0c2511d34040028a85949412d3b91bde72d56a2f4c644f011c4039aeccbc07da6e0514aefd620442862f711  dovetail-auctions" | sha512sum -c --strict
   openssl dgst -sha3-512 dovetail-auctions | grep -q '= 9367b280826da05975121cc1914ba7c242296e0a5d8c3b3939af9ef4920c1c05f01eb284c4af5f1aeb09edda7cdb89bf1cdaff535def245a49ede6916210fe49$' && echo 'SHA3-512: OK' || echo 'SHA3-512: FAILED'
   ```

If the hashes match, your executable is exactly the one we built. If they don't:
- check that you are on the commit above;
- check that `lean --version` reports 4.34.1;
- check that the build used Mathlib's downloaded files;
- if all three are right, please open an issue. The build has been reproduced only on
  our machine so far, so a mismatch on another machine is worth knowing about.

`dovetail-auctions provenance` also prints the SHA-256. That is only a convenience,
because a modified program can print any hash. Always hash the file yourself.

**What this check does not cover.**
- **Where the hashes come from.** They are as trustworthy as this repository: anyone
  who can change the repository can change the hashes. Signed releases (see
  `docs/RELEASING.md`) will remove that weakness.
- **Whether your source is genuine.** A match shows that your executable was built
  from the commit above. It doesn't prove that commit is genuine.
- **What "verified" covers.** The executable runs the proved Lean functions only as far
  as described in [Known limits](#known-limits).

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

### Web interfaces (unverified)

Both run the executable and show its output; neither computes a result.
- **`webapp/`:** one person enters every input, for any mechanism.
- **`webapp/single-machine/`:** auctions with several participants, all on one computer.
  - The host creates an auction and gets one private link per participant.
  - Each participant submits one bid on their own page.
  - When everyone has bid, the server runs the executable once on all the bids, and
    every page shows its output and the command to re-run it. The host can cancel an
    auction while it is open.
  - It listens on `127.0.0.1` only, so every participant's page is on the same computer.
- **`webapp/lan-cloudflare/`:** the same server, online, through a free Cloudflare quick
  tunnel.
  - Participants join from any device, on any network, over HTTPS.
  - No port is opened on this computer, and no Cloudflare account is needed.
  - It adds a host key (only the host creates auctions), a rate limit per client and
    auction expiry.
  - **Needs `cloudflared`:** `sudo pacman -S cloudflared` on Arch. On Ubuntu, use
    Cloudflare's `.deb` or apt repository; `webapp/lan-cloudflare/README.md` gives the
    commands.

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
| `webapp/single-machine/README.md` | Auctions with several participants on one computer: private bid links, results from the executable |
| `webapp/lan-cloudflare/README.md` | The same auctions online through a Cloudflare tunnel: setup, protections, what you trust |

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
| `tests/run_tests.sh` | about 1 min | build, audit regressions, verifier, manifest, verified-build and independent-verifier tests (the cases that fail before a build), user guide examples, the web interfaces |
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
  webapp/single-machine/ multi-participant auctions on one computer (unverified)
  webapp/lan-cloudflare/ the same, online through a Cloudflare tunnel (unverified)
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
3. **Add a general, computable second-price auction.** This means a computable version
   of `AuctionMechanism` for any number of bidders, with a proof that it equals the
   current definition. It is the natural first new mechanism.
4. **Prove more of the program:**
   - general proofs for the fixed-size mechanisms;
   - the command-line parsing.
5. **Narrow the trusted toolchain.** Hash clang and the linker separately, and find a
   way to detect a toolchain that misreports its version.
6. **Grow the online auctions (`webapp/lan-cloudflare/`):**
   - each participant can download the round and check the result with their own
     executable, in one command;
   - a permanent address: a named Cloudflare tunnel on our own domain, or a small
     server;
   - later: commit-reveal sealed bidding and proper accounts.
7. **Later:** other platforms.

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
- **Citation linkage is syntactic:** a shared computed function does not establish
  the usefulness of a proposition or that the interface enforces its hypotheses.
  The documented midpoint-rule comparison is exempt from this linkage check.
- **clang and the linker are not hashed separately.** They are covered by the
  toolchain check.
- **A fake toolchain that lies about its version** cannot be detected.
- **What the pipeline can do:** it makes tampering detectable. It cannot stop anyone
  from running modified software.
