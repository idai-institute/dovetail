# Verifying dovetail-auctions

This document explains what the verified build and the release checks of
`dovetail-auctions` establish, how to run them, and what they do not cover.

- [In short](#in-short)
- [Architecture](#architecture)
- [How the Lean proofs relate to the executable](#how-the-lean-proofs-relate-to-the-executable)
- [How the C is generated](#how-the-c-is-generated)
- [What is hashed](#what-is-hashed)
- [How the reference hashes are authenticated](#how-the-reference-hashes-are-authenticated)
- [Checking a downloaded executable](#checking-a-downloaded-executable)
- [The official verified build](#the-official-verified-build-lake-build-verified)
- [Independent verification of a release](#independent-verification-of-a-release)
- [Offline verification](#offline-verification)
- [When verification fails](#when-verification-fails)
- [How maintainers publish a release](#how-maintainers-publish-a-release)
- [Trusted computing base and limitations](#trusted-computing-base-and-limitations)

## In short

The pipeline establishes two things:
- **Artifact identity.** The executable is exactly the one built from one signed
  commit, through signed generated C, with a signed toolchain. Any changed, missing or
  extra file is detected.
- **Proof checking.** Lean's kernel checks the proofs the executable relies on, and the
  build's audit checks that each cited theorem is about the code the executable runs.

It does **not** formally verify the Lean-to-C compiler, the C compiler, the linker or the
Lean runtime. It proves that these were the expected ones, used in the expected way, not
that they are correct. Section [Trusted computing base](#trusted-computing-base-and-limitations)
lists everything that is trusted.

Verification makes tampering **detectable**. It cannot stop anyone from running modified
software; it tells you whether the software you have is the released one.

## Architecture

```
Dovetail/ (Lean: mechanisms and proofs)
   │  imported by
lean2exec/DovetailAuctions/ (Lean: the executable's core, CLI and verifier)
   │  lake build: kernel-checks every proof, runs AuditGuarantees
   ▼
generated C (.lake/build/ir/*.c), one file per module of the import closure
   │  clang from the Lean toolchain, one fixed command
   ▼
objects + Lean runtime libraries ──(link)──► dovetail-auctions
```

The release adds a signed record of every stage:

| Stage | Recorded in the release manifest as |
| --- | --- |
| The commit and each of its files | `dovetail_commit`, `source_files`, `executable_source_files` |
| The toolchain | `toolchain`, `lean_githash` |
| Prebuilt dependencies (Mathlib, Batteries, ...) | `artifacts.dependency_artifacts` |
| Generated C | `artifacts.c_files`, `generated_c_sha256` |
| Compiler and link commands | `artifacts.compile_command`, `link_command`, `link_args`, `link_order` |
| Linked toolchain libraries | `artifacts.toolchain_libs` |
| The executable | `executable_sha256` |

The components:

| Component | Role |
| --- | --- |
| `AuditGuarantees.lean` | Runs during every `lake build` of the executable; fails the build if a guarantee does not hold (below) |
| `scripts/closure.lean`, `scripts/c_manifest.py` | Compute the import closure and the deterministic artifact manifest |
| `scripts/release_manifest.py`, `scripts/release.sh` | Maintainer: build, describe and sign a release |
| `scripts/authenticate_manifest.py` | Fetch (online) or read (offline) a release manifest and check its signature |
| `verify-artifacts` (`DovetailAuctions/Verify/`) | The hash comparator, written in Lean, with proofs that acceptance means identical file sets and digests |
| `scripts/build_verified.py` (`lake build verified`) | The official verified build |
| `scripts/verify_release.sh` | The independent verifier: bash, git, sha256sum, ssh-keygen and coreutils |

## How the Lean proofs relate to the executable

Every `lake build` of `dovetail-auctions` first builds and runs `AuditGuarantees`. It
fails the build unless all of the following hold:

1. **The cited theorems are proved.** Each of the 92 theorems the program cites uses only
   the axioms `propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no extra axiom.
2. **The compiled code stays inside the verified core.** The audit walks the compiled IR
   from every executed mechanism function, and from `DovetailAuctions.Cli.main`. The
   program reaches Dovetail code only through its core, and calls no code implemented
   outside Lean's core libraries.
3. **The verifier is pure Lean.** `verify-artifacts` reaches only Lean core code.
4. **Citations are linked to executed code.** The audit checks for shared computed
   functions between each theorem statement and its mechanism's executed functions
   (`Core.executedFunctionsOf`). The explicitly listed `midpoint_manipulable` comparison
   theorem is exempt because it describes a rule the executable does not run.
5. **The executed definitions pass the axiom policy.** They use only the three standard
   axioms, and `sorryAx` is unreachable.
6. **Lean's core is the real one.** Every `Init`, `Std` and `Lean` module comes from the
   toolchain's library, not from a file planted on the search path.
7. **The entry points are the expected wrappers.** `Main.lean` and `VerifyMain.lean` are
   exactly the expected text.

The verified build adds `leanchecker`. It replays every declaration of the 76 Dovetail and
`lean2exec` modules in the executable's closure through the kernel again, independently of
the elaborator.

The citation linkage check is syntactic. A tautology mentioning an executed function
can satisfy it; the check does not establish that a cited proposition is a meaningful
guarantee, or that the interface enforces all of its hypotheses. Review the theorem's
statement and the mechanism's stated scope as well as the audit result.

What a theorem guarantees is stated in `docs/USER_GUIDE.md` for each mechanism. The
guarantees are about the Lean functions; the input parsing and output formatting around
them are tested, not proved.

## How the C is generated

Lean compiles each module to one C file (`.lake/build/ir/<Module>.c`). The executable
needs the C of every module in its import closure: Dovetail, `lean2exec`, and the parts
of Mathlib, Batteries and the other dependencies it imports (3,134 files in all). The Lean
core's modules are not compiled again; they are the toolchain's prebuilt libraries.

All 3,134 files are compiled with one command: the toolchain's own `clang`, its own
headers and sysroot, `-O3 -DNDEBUG`, and no host compiler or host header. They are linked
by the toolchain's `clang`/`ld.lld` with the toolchain's static libraries. The build is
reproducible: the same commit and toolchain give the same executable, byte for byte, in
any directory. A fresh second build gives an identical artifact manifest
(`tests/determinism.sh`).

**Why sources and C are checked separately.** Different sources can produce identical
C: for example, a proof that changes while the code stays the same, or a theorem that
is deleted. Checking only the C would therefore not authenticate the proofs. Checking
only the sources would not detect a changed compiler output. The release signs both,
and every verification path checks both.

## What is hashed

Everything uses SHA-256.

| Item | What exactly |
| --- | --- |
| `source_files` | Every file of the commit, as `git archive` produces it (path and content), checked in both directions; also the list of files with an executable bit |
| `lean_source_sha256` | An aggregate of `source_files` |
| `dependency_lock_sha256`, `build_configuration_sha256` | Aggregates of the two `lake-manifest.json` files, and of the toolchain files and lakefiles |
| `lean_githash` | The output of `lean --githash` of the toolchain |
| `dependency_artifacts` | Each prebuilt `.olean`, `.olean.server` and `.olean.private` of every dependency module the executable imports (9,174 files) |
| `c_files`, `generated_c_sha256` | Each generated C file, by stable path `<package>/<Module/Path>.c`, and their aggregate |
| `compile_command`, `link_command`, `link_args`, `link_order` | The exact commands, with the toolchain directory written `$LEAN_PREFIX` |
| `toolchain_libs` | Each toolchain library and runtime object the link uses (23 files) |
| `executable_sha256` | The executable |

An aggregate is the SHA-256 of the lines `path NUL sha256 LF`, sorted by path. The
manifest is JSON (`release-manifest.json`, schema version 1).

For the independent verifier, each release also carries the same lists as plain text
in `sha256sum` format, so that they can be checked without a JSON parser:
- `release-info.txt`;
- `sources.sha256` and `executable-files.txt`;
- `dependencies.sha256` and `c-files.sha256`;
- `toolchain-libs.sha256`;
- `compile-command.txt`, `link-command.txt`, `link-args.txt` and `link-order.txt`.

`release-info.txt` records the SHA-256 of `release-manifest.json`, so the text files and
the JSON manifest are bound to each other.

## How the reference hashes are authenticated

Each release is signed with the maintainers' OpenSSH key, in the namespace
`dovetail-auctions-release`. Two signatures cover it:
- `release-manifest.json.sig` signs the JSON manifest, which `lake build verified` uses;
- `SHA256SUMS.sig` signs `SHA256SUMS`, which lists the SHA-256 of every other release
  file, including the manifest, the executable, the text files and `verify_release.sh`.

The trust anchor is an OpenSSH `allowed_signers` line, which you obtain independently of
the repository: from the project website, and from the release notes on GitHub. Compare
the key fingerprint across both. The line has this form (the principal and key here are
examples):

```
releases@dovetail namespaces="dovetail-auctions-release" ssh-ed25519 AAAA...
```

No key exists yet: no release has been published. Until one is, there is nothing to
trust, and no placeholder key or hash is published.

Every check also requires the release name you expect, such as `v0.1.0`, never "latest".
An older release, which is also validly signed, is therefore rejected.

The tools refuse an `allowed_signers` file inside the repository. Whoever can change the
repository could otherwise also change the anchor.

## Checking a downloaded executable

You need `ssh-keygen` (OpenSSH 8.2 or later) and `sha256sum`. Download
`dovetail-auctions`, `SHA256SUMS` and `SHA256SUMS.sig` from the release into one
directory, then run:

```sh
ssh-keygen -Y verify -f allowed_signers -I releases@dovetail \
  -n dovetail-auctions-release -s SHA256SUMS.sig < SHA256SUMS
grep '  dovetail-auctions$' SHA256SUMS | sha256sum -c --strict
```

The first command must print `Good "dovetail-auctions-release" signature`. The second
must print `dovetail-auctions: OK`. Then check the release name inside the signed
files, so that an older release cannot be passed off as the one you asked for. Download
`release-info.txt` too and check it:

```sh
grep '  release-info.txt$' SHA256SUMS | sha256sum -c --strict
grep '^release ' release-info.txt          # must name the release you wanted
```

This shows that the binary is the released one. To check how it was made, use the
next two sections.

## The official verified build (`lake build verified`)

This builds the executable from source and accepts it only if every stage matches the
signed manifest. It needs a clone of the repository at any commit that has
`lake build verified`, elan, and the prebuilt dependencies (`lake exe cache get` in the
repository root). It takes about 30 minutes, and on a shared host it should run under a
memory limiter.

```sh
cd lean2exec
DOVETAIL_RELEASE=v0.1.0 \
DOVETAIL_ALLOWED_SIGNERS=$HOME/dovetail/allowed_signers \
DOVETAIL_PRINCIPAL=releases@dovetail \
  lake build verified
```

By default it fetches the manifest and its signature from the release over HTTPS. For
other settings (offline files, a different URL, work directory, jobs), see the
configuration list at the top of `scripts/build_verified.py`.

It stops at the first failure. Its steps:
1. Remove `lean2exec/dist/`.
2. Authenticate the manifest.
3. Pin the toolchain by its githash, and from then on run only its binaries, in a
   cleared environment.
4. Extract the signed commit with `git archive` into a private directory and check
   every file in both directions. From then on it runs the checked copy of the script.
5. Check the prebuilt dependencies.
6. Build from source, which kernel-checks every proof and runs the audit. Run
   `leanchecker`. Recheck the sources and dependencies with `verify-artifacts`, built
   from the checked sources.
7. Stage the generated C read-only and check it.
8. Check the toolchain libraries, compile the staged C with the signed command, link
   it, and check that the linker read exactly the checked inputs.
9. Check the executable's hash and publish it to `lean2exec/dist/dovetail-auctions`,
   with the manifest.

Only `lean2exec/dist/dovetail-auctions` is the verified executable. The output of a
plain `lake build` (`.lake/build/bin/`) is not.

**Its trust limit.** `lake build verified` runs the lakefile and the script of the
repository you run it in. If an attacker controls that repository, this command proves
nothing. That is what the independent verification below is for.

## Independent verification of a release

`verify_release.sh` uses only bash, git, `sha256sum`, `ssh-keygen` and coreutils. It
takes nothing from the repository it checks: no Python, no Lake target and no verifier
from the repository. The two commands that authenticate the script itself, and the
equivalent manual commands below, are published with the key fingerprint, outside the
repository.

1. Download all the release files into an empty directory `assets/`.
2. Authenticate them, the script included:

   ```sh
   cd assets
   ssh-keygen -Y verify -f ~/dovetail/allowed_signers -I releases@dovetail \
     -n dovetail-auctions-release -s SHA256SUMS.sig < SHA256SUMS
   sha256sum -c --strict SHA256SUMS
   ```

3. Run the script:

   ```sh
   bash verify_release.sh v0.1.0 ~/dovetail/allowed_signers releases@dovetail \
     ./ /path/to/dovetail-clone --checkout
   ```

| Check | What it does |
| --- | --- |
| 1 | The signature of `SHA256SUMS`, on a private copy of the files |
| 2 | Every file against `SHA256SUMS` |
| 3 | The release name; that `release-manifest.json` is the manifest the text files came from |
| 4 | The executable against `executable_sha256` |
| 5 | The signed commit, extracted with `git archive`: every file against `sources.sha256` in both directions, and the executable bits |
| 6 | With `--checkout`: your clone's working tree is exactly the signed commit (files ignored by git aside) |

It takes a few seconds and prints `RELEASE VERIFIED` at the end.

**Rebuilding the executable yourself.** Add `--build WORKDIR PACKAGES`, where
`PACKAGES` is a `.lake/packages` directory filled by `lake exe cache get`. `WORKDIR` needs
about 1 GB on the same file system as `PACKAGES`. The rebuild:
- checks the toolchain's githash and the prebuilt dependencies;
- builds the signed commit from source, which kernel-checks the proofs and runs the
  audit, then runs `leanchecker`;
- checks that the build did not change the sources;
- checks every generated C file and the toolchain libraries;
- compiles and links the C itself, with the signed commands;
- requires the result to equal the signed hash.

It takes about 30 minutes. The rebuilt executable is left in `WORKDIR`.

In `--build`, Lake runs the lakefile of the **signed** commit, after that commit has been
authenticated. The verifier then checks Lake's C output itself, and compiles and links
it without Lake.

**The same, by hand** (steps 1–5), in the `assets` directory after step 2 above:

```sh
grep '^release ' release-info.txt                     # the release you expected
commit=$(awk '$1 == "commit" { print $2 }' release-info.txt)
mkdir ../src && git -C /path/to/dovetail-clone archive "$commit" | tar -x -C ../src
(cd ../src && sha256sum -c --strict --quiet ../assets/sources.sha256)
(cd ../src && find . -type f -printf '%P\n' | LC_ALL=C sort) \
  | diff - <(cut -c67- sources.sha256 | LC_ALL=C sort)  # no missing or extra file
```

Then, to rebuild:
1. Build `lean2exec` in `../src` with the toolchain named in `release-info.txt`, and
   check that its `lean --githash` equals `lean_githash`.
2. Check the generated C against `c-files.sha256`.
3. Compile each file with `compile-command.txt` and link them in `link-order.txt` order
   with `link-command.txt` and `link-args.txt`.
4. Compare `sha256sum` of the result with `executable_sha256`.

`verify_release.sh` does exactly this.

## Offline verification

Nothing above needs the network once you have the files.

- **Checking a downloaded executable** and **independent verification**: copy the
  release files and a clone of the repository to the offline machine.
- **`--build`**: the offline machine also needs the toolchain (installed by elan) and
  the prebuilt dependencies (`lake exe cache get`), fetched beforehand.
- **`lake build verified`** offline: give it the downloaded manifest and signature:

  ```sh
  DOVETAIL_MANIFEST=/path/release-manifest.json \
  DOVETAIL_SIGNATURE=/path/release-manifest.json.sig \
  DOVETAIL_RELEASE=v0.1.0 DOVETAIL_ALLOWED_SIGNERS=... DOVETAIL_PRINCIPAL=... \
    lake build verified
  ```

  The signature is checked exactly as online.

## When verification fails

Every tool stops at the first failure and says which check failed and why:
- `lake build verified`: `VERIFIED BUILD FAILED at step N (...)`;
- `verify_release.sh`: `RELEASE VERIFICATION FAILED at N: ...`.

The message names the file, digest or value that differed. The exit status is 1 for a
failed check and 2 for a usage or configuration error. After a failed
`lake build verified`, `lean2exec/dist/` holds no executable; its private build directory
is removed.

What a failure means:
- **Signature** (step 1 or 2): the manifest was not signed by the key you trust, or not
  for releases. Do not use the files. Check that you have the right `allowed_signers`
  line.
- **Release name**: you were given a different release, possibly an older one, than the
  one you asked for.
- **Sources, dependencies, C, libraries or executable**: something differs from what was
  released. It could be a changed source, a stale or forged cache file, a different
  toolchain, a modified script, or a compromised download. Do not use the result. Fetch
  the repository, the dependencies (`lake exe cache get`) or the release files again from
  a source you trust, and rerun the check. If it still fails, report it to the
  maintainers with the full output.

Never work around a failure by editing the manifest, the allowed signers or the scripts.

## How maintainers publish a release

See `docs/RELEASING.md`. In short:
1. Set the release name in `DovetailAuctions/Release.lean` and commit.
2. On a clean, built checkout, run `scripts/release.sh`. It:
   - builds and writes the manifest;
   - signs the manifest and `SHA256SUMS`;
   - checks both signatures;
   - runs `verify_release.sh` on its own output;
   - prints the upload command.
3. Publish the files, the key fingerprint and the verification commands.

## Trusted computing base and limitations

These are trusted, not verified:

- **The Lean kernel.** It checks the proofs; `leanchecker` checks them a second time
  with the same kernel.
- **The Lean compiler (Lean to C).** It is not verified. The C it produces is
  authenticated, which shows it is the expected C, not that it is correct.
- **The toolchain's `clang` and `ld.lld`.** They are not verified. They are identified by
  the toolchain's `lean --githash` and run with recorded commands; their own binaries are
  not hashed separately.
- **The Lean runtime and the toolchain libraries.** These are the Lean runtime and core
  libraries (with the runtime primitives the compiled code calls), and the static GMP,
  libuv, OpenSSL and libunwind the toolchain ships, plus its glibc link stubs. They are
  hashed (`toolchain_libs`), not verified.
- **Prebuilt Mathlib and other dependencies.** They are authenticated by hash, not
  rebuilt. Their proofs were checked when they were built. `leanchecker` replays only the
  Dovetail and `lean2exec` modules.
- **The C library (glibc), the operating system and the hardware.**
- **The verification tools:** git, `sha256sum`, `ssh-keygen`, bash, coreutils, and
  Python for `lake build verified`.
- **SHA-256 and Ed25519**, and the secrecy of the release signing key.
- **The code outside the proofs.** The input parsing, the output formatting, the
  interactive mode and the web interface are tested, not proved; the web interface is
  explicitly unverified.

Further limits:
- **Same machine, so far.** Reproducibility has been checked across directories and
  fresh builds on one machine. It has not yet been checked on a second machine.
- **`lake build verified` trusts its repository.** It trusts the lakefile and the
  scripts of the repository it runs in. Only the independent workflow does not.
- **The dependency cache is linked, not copied.** The verified build hard-links the
  immutable files of your dependency cache instead of copying them. It checks them
  before and after the build, but it cannot prevent another process running as you
  from changing them in between.
- **`provenance` is not a security check.** `dovetail-auctions provenance` reports a
  hash of the running file, but a modified program can print anything. Use the checks
  above.
