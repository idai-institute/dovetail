# Releasing dovetail-auctions

This is the maintainer procedure for publishing a signed release. What users check, and
why, is explained in `docs/VERIFICATION.md`.

No release has been published yet, and no release key exists. Nothing in the repository
is a key, a placeholder hash or a trust anchor.

## 1. The release key (once)

Create an Ed25519 key on a machine you control, outside any repository, with a
passphrase:

```sh
ssh-keygen -t ed25519 -C releases@dovetail -f ~/.ssh/dovetail-release
```

Protect it:
- Keep the private key offline or on a hardware token (`ssh-keygen -t ed25519-sk`
  also works, since signing goes through `ssh-keygen -Y sign`).
- Keep an encrypted backup in a second place.
- Never commit it, copy it into a repository, or put it on a CI server. `release.sh`
  refuses a key inside the repository, and the repository's secret scanner checks the
  whole history.

Write the trust anchor, the `allowed_signers` line, with the namespace restriction:

```sh
echo "releases@dovetail namespaces=\"dovetail-auctions-release\" $(cut -d' ' -f1,2 ~/.ssh/dovetail-release.pub)" \
  > ~/dovetail-allowed_signers
ssh-keygen -lf ~/.ssh/dovetail-release.pub    # the fingerprint to publish
```

Publish the line and the fingerprint **outside the repository**: on the project website
and in every release's notes on GitHub. Users compare the two. A trust anchor inside the
repository is worthless, because whoever can change the repository could change it too.

**If the key is lost or compromised:**
1. Create a new key.
2. Publish the new line, and a statement that names the old key's fingerprint and the
   last release it signed, on the same channels.
3. Re-sign the affected releases if needed.

Verifiers that still hold the old line keep accepting the old key, so the announcement
must say to replace it.

## 2. Prepare the release commit

1. On the release branch, set the release name, for example `v0.1.0`:
   - set `name` in `lean2exec/DovetailAuctions/Release.lean`;
   - set `version` too, if the program version changes.
2. Add a `lean2exec/CHANGES.md` entry and regenerate the source manifest:

   ```sh
   python3 scripts/source_manifest.py --write
   ```

3. Commit and push. The working tree must be clean: `release.sh` refuses any changed
   or untracked file.

## 3. Build, sign and check

On a machine with elan and the prebuilt dependencies (`lake exe cache get` in the
repository root), from the clean release commit:

```sh
lean2exec/scripts/release.sh v0.1.0 ~/.ssh/dovetail-release ~/dovetail-allowed_signers \
  releases@dovetail ~/dovetail-releases
```

On a shared host, run it under the resource limiter (`scripts/resource_limited_run.py`).
It:
1. builds the executable and checks that it reports release `v0.1.0`;
2. writes `release-manifest.json` (`scripts/release_manifest.py`), with every file of
   the commit and every build artifact;
3. signs the manifest (`ssh-keygen -Y sign -n dovetail-auctions-release`; it asks for
   the passphrase);
4. authenticates the signature with `allowed_signers`, as `lake build verified` will;
5. copies the executable and checks its hash;
6. writes the plain-text verification files (`scripts/verification_files.py`) and copies
   `verify_release.sh`;
7. writes `SHA256SUMS` over all these files and signs it (a second passphrase prompt);
8. runs `verify_release.sh --checkout` on the result, as users will;
9. moves everything to `~/dovetail-releases/v0.1.0/` and prints the upload commands.

It uploads nothing.

Before publishing, run the whole test suite on the release commit, including a dry run
of this procedure with a test key (about 2.5 hours):

```sh
python3 scripts/resource_limited_run.py -- lean2exec/tests/run_tests.sh --full
```

Then run the slow checks on the real release:
- **The official build**, offline, from a fresh clone:

  ```sh
  DOVETAIL_RELEASE=v0.1.0 DOVETAIL_ALLOWED_SIGNERS=~/dovetail-allowed_signers \
  DOVETAIL_PRINCIPAL=releases@dovetail \
  DOVETAIL_MANIFEST=~/dovetail-releases/v0.1.0/release-manifest.json \
  DOVETAIL_SIGNATURE=~/dovetail-releases/v0.1.0/release-manifest.json.sig \
    lake build verified
  ```

- **The independent rebuild:**

  ```sh
  bash ~/dovetail-releases/v0.1.0/verify_release.sh v0.1.0 ~/dovetail-allowed_signers \
    releases@dovetail ~/dovetail-releases/v0.1.0 /path/to/clone --build /path/to/work \
    /path/to/dovetail/.lake/packages
  ```

Each takes about 30 minutes. Ideally, run the second one on another machine, which also
checks that the build is reproducible across machines.

## 4. Publish

From a checkout of the release commit:

```sh
git tag -s v0.1.0 && git push origin v0.1.0
gh release create v0.1.0 ~/dovetail-releases/v0.1.0/*
```

The release files:

| File | Purpose |
| --- | --- |
| `dovetail-auctions` | The executable (Linux x86-64) |
| `release-manifest.json`, `.sig` | The signed manifest, used by `lake build verified` |
| `SHA256SUMS`, `SHA256SUMS.sig` | The signed list of all release files |
| `release-info.txt`, `*.sha256`, `*.txt` | The manifest as plain text, for the independent verifier |
| `verify_release.sh` | The independent verifier |

Publish these in the release notes and on the website, outside the repository:
- the `allowed_signers` line and the key fingerprint;
- the executable's SHA-256 (`executable_sha256` in `release-info.txt`);
- the verification commands below.

These copies are what users rely on if the repository is attacked.

```text
Verify dovetail-auctions <RELEASE>
(signing key fingerprint: <FINGERPRINT>)

allowed_signers line:
  releases@dovetail namespaces="dovetail-auctions-release" ssh-ed25519 <KEY>

1. The executable only (download dovetail-auctions, release-info.txt, SHA256SUMS
   and SHA256SUMS.sig):
   ssh-keygen -Y verify -f allowed_signers -I releases@dovetail \
     -n dovetail-auctions-release -s SHA256SUMS.sig < SHA256SUMS
   grep -E '  (dovetail-auctions|release-info.txt)$' SHA256SUMS | sha256sum -c --strict
   grep '^release ' release-info.txt          # must print: release <RELEASE>

2. Everything (download all release files, then also):
   sha256sum -c --strict SHA256SUMS
   bash verify_release.sh <RELEASE> allowed_signers releases@dovetail . <clone> --checkout
   # add --build <workdir> <packages> to rebuild the executable from source
```

## 5. After publishing

- Download the published files into an empty directory and run the commands above,
  exactly as a user would.
- Ask someone else to verify the release on their own machine and toolchain install,
  ideally with `--build`.
- Keep `~/dovetail-releases/v0.1.0/`. The files are reproducible except the signatures.
