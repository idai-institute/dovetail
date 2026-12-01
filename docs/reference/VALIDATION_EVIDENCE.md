# Validation evidence records

`scripts/validate.py --evidence-dir <new-directory>` records the commands it
actually executes, their combined output, exit codes, timing and source identity.
The directory must be new and outside the checkout. CI produces one artifact per
commit, workflow run and attempt, including records of failed validation.

## Generate and verify

On the shared Linux host, use the process-tree limiter for the validation run:

```sh
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py --core --evidence-dir /tmp/dovetail-core-run-1
python3 scripts/validation_evidence.py /tmp/dovetail-core-run-1 --against-worktree
```

Omit `--core` for the full formal-validation workflow. Use `--require-clean` when
generating evidence that must match `HEAD`; CI also checks that the checkout
matches `GITHUB_SHA`. To verify a downloaded artifact, supply the full expected
commit SHA obtained independently from the PR, tag or workflow run:

```sh
python3 scripts/validation_evidence.py /path/to/downloaded-evidence --expect-commit <full-commit-sha>
```

For pull-request runs, the default checkout is GitHub's test merge commit, which
can differ from the PR head. Use the checked-out SHA shown by the workflow when
verifying that artifact; the receipt describes the tested merge result.

`--against-worktree` additionally compares the recorded inputs with the current
checkout. It performs no Lean build. Verification fails for an unsuccessful or
incomplete run, changed inputs, altered logs, a mismatched commit or missing files.
An edited local run can pass its checks and be verified against its exact source
bytes, while `inputs_match_commit` remains false; it cannot pass the commit check.
Source symlinks are also conservatively treated as requiring byte-bound evidence:
Git records a link target, without necessarily pinning its contents.
Commit matching compares the actual file bytes and executable modes with Git's
stored blob objects. Index flags such as `assume-unchanged` and `skip-worktree`,
or an ignored executable-mode change, cannot hide an edited input.

## Contents and scope

| Artifact | Contents |
|---|---|
| `receipt.json` | Schema `dovetail-validation-evidence-v1`, profile, result, timestamps, source identity, runtime versions, CI identifiers, command records, check axes and artifact hashes |
| `receipt.sha256` | SHA-256 of the exact receipt bytes |
| `inputs.json` | Sorted input paths, content hashes, executable flags and symlink targets, plus the existing Lean/checker/manifest fingerprint |
| `lean-toolchain`, `lake-manifest.json` | Exact compiler and dependency pins at the start of the run |
| `command-NNN.log` | Combined stdout/stderr for the corresponding command in the receipt |
| `protocol-reports.json` | Fresh model-certificate reports, only when full protocol validation completes |

The input inventory includes tracked files, nonignored untracked files, and Lean
sources discovered by the existing provenance guard, including ignored and aliased
Lean sources. Git metadata and build caches are not inputs. Generated report paths
are excluded: `review/{build-output,audit-output,catalog-output}.txt`,
`review/protocol-output.json`, `review/kernel.txt`, and the generated module and
protocol catalog pages under `docs/reference/`. Their changing output cannot
silently change a source claim. Command logs and fresh protocol reports are hashed
separately as evidence artifacts.

The derived `source-manifest.sha256` is also excluded: refreshing its checksums
after generating reports must not invalidate the run. Evidence hashes the actual
source files directly, so updating this manifest cannot conceal a source change.

The overall input fingerprint is the SHA-256 of the canonical `inputs.json`
serialization (UTF-8 JSON, sorted keys, two-space indentation and a final newline).
The receipt's `source.input_sha256` and `final_input_sha256` must agree. The
`proof_source_sha256` inside the inventory is the existing checker fingerprint;
it has a narrower scope and is not interchangeable with the complete input hash.
The Git commit must also remain unchanged during the run.

| Check axis | Core | Full |
|---|---|---|
| Metadata, production build, axiom audit, library references | Required | Required |
| Concrete request-template instances | Required | Required |
| Full regression/demo/CLI sequence | `not_run` | Required |
| Independent whole-library kernel replay | `not_run` | Required |
| All model protocol certificates, joined to that replay | `not_run` | Required |
| Human semantic review | `not_assessed` | `not_assessed` |
| Truth of external deployment assumptions | `not_assessed` | `not_assessed` |

Each passed automated check points to a successful command from this execution.
Kernel and protocol statuses are recorded only after their structured outputs
have passed the validator's consistency checks. The profile cannot succeed with
a required axis missing. A failed later stage preserves earlier command results
but the receipt as a whole remains failed. An abrupt kill may leave partial files
without a final receipt; those files are not successful validation evidence.

The full profile covers `scripts/validate.py`. Native Rust/compiler/WebAssembly
steps later in the GitHub "library: full validation" job have separate workflow logs: a successful
formal receipt does not certify those later steps or the entire job. Check the
overall workflow result and its other evidence as well. The separately pinned
`rust/verification/` project retains its own validation boundary.

## Trust and reproducibility

Receipts make the checked inputs and executed commands inspectable and detect
accidental drift or modification. They are not cryptographic signatures. Someone
who can replace a receipt and its checksums can fabricate a record; obtain artifacts
from a trusted CI run and review the executed source at the expected commit.
GitHub's artifact retention policy also limits how long workflow artifacts remain
available; retain release evidence with the release when longer retention is needed.
See [GitHub's artifact documentation](https://docs.github.com/en/actions/tutorials/store-and-share-data).

The lockfile identifies dependencies; the record does not attest to the installed
compiler binaries, dependency working trees, OS or native runtime. Reproduction
requires the pinned sources/toolchain and a fresh execution. Start/end inventory
checks are not a sandbox against a process that mutates inputs and restores them
mid-run. Keep inputs unchanged throughout validation.

Human review belongs in the PR review history, with the reviewed commit and claim
scope. Follow the [semantic review criteria](../LIBRARY_CONTRIBUTIONS.md#semantic-review).
The catalog's historical receipts remain historical, and these records never set
an entry's human-review flag or imply that deployment assumptions hold.
