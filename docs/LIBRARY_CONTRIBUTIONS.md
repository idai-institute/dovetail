# Contributing to the protocol library

For discovery, installation and publication of released versions, see the
[default registry and local sources](LIBRARY_REGISTRY.md). Submission opens a
reviewable contribution; publishing a signed registry version is a separate
maintainer action.

The library lives with the checker so that changes to definitions, proofs,
templates and their assumptions can be reviewed together. Git records authorship
and revisions; CI produces evidence for an exact source snapshot. The
[catalog](LIBRARY.md) is generated from the entry JSON files.

## Choose the right artifact

| Kind | What it contributes | What its references establish |
|---|---|---|
| Property | A precise specification of a guarantee | The definition exists; a protocol still needs a proof |
| Primitive | An interface or ideal contract used by protocols | The declared model and its premises exist |
| Proof | A reusable theorem or a theorem about a particular model | The named proposition under its quantified assumptions |
| Template | A certified model or a requester/candidate source skeleton | A concrete certificate or tested instance within its stated scope |

Use `library/entries/{properties,primitives,proofs,templates}/<id>.json` for an
entry whose dependencies are available and audited. IDs are stable lowercase
words separated by hyphens. Keep the filename, `id` and `kind` consistent, and
use `related` IDs to connect properties, primitives, proofs and templates.

Use `library/proposals/` for incomplete templates or missing formalization
dependencies. Use `experiments/` for exploratory sources and search results.
Neither location supplies production proof evidence. Promotion requires the
same checks and review as a new active entry; an old `validated` flag is not
evidence of a working instance.

## Prepare a contribution

### Submit through Dovetail

Use `dovetail library` to contribute as well as discover and install protocols.
Its `submit`, `submission`, `submissions`, `prepare`, `export` and `publish`
subcommands invoke the same typed tools available through `dovetail call`, MCP
and HTTP. Contribution responses include status, review requirements and
`next_actions` with typed arguments and copyable CLI commands for the same home
and identity.

The unified CLI, MCP and HTTP tool registry includes `library.submit`,
`library.submission`, `library.submissions`, `library.export`, `library.prepare`
and `library.publish`. These operations require a local operator session; remote
peer requests cannot use the operator's Git or GitHub credentials.

`library.submit` accepts a catalog `entry`, a `rationale`, and a `files` object
mapping new repository-relative paths to source text. It supports all four entry
kinds, including protocol templates. Supply the new protocol's Lean modules,
manifest and meaningful regression tests together. Allowed new files are
`Dovetail/**/*.lean`, `protocols/<slug>.json` and `tests/test_<name>.py`.
References may also point to existing library modules. Existing files, checker
scripts, workflow configuration and secrets cannot be overwritten through this
submission interface. Changes to existing sources use the ordinary reviewed PR
workflow.

The sequence is:

1. Inspect `tools.describe library.submit`, then submit the contribution JSON.
   Dovetail stores an immutable proposal and returns its digest. Repeating the
   same proposal at the same base commit returns the same digest. No submitted
   Lean or Python code executes, and nothing is pushed.
2. Call `library.prepare` with `{"submission":"<digest>"}`. This makes an
   isolated Git worktree at the recorded base commit, adds the new files and
   catalog entry, imports new production modules into `Dovetail.lean`, regenerates
   the catalog/reference checks and checksum inventory, and creates a local
   review commit. The active checkout stays unchanged.
3. Review the prepared diff with `library.export`, using `artifact: "patch"`.
   Large patches are returned in character-offset chunks; follow `next_offset`
   until `complete`. `artifact: "proposal"` exposes the original submitted
   material through the same tool. The response also gives local worktree and
   patch paths for a human reviewer. Preparation performs metadata checks only;
   it never reports a proof check as passed.
4. When ready to publish, call `library.publish` with the submission digest,
   `expected_commit` from preparation, and `expected_repository`, such as
   `idai-institute/dovetail`. Optional `remote` and `base` default to `origin` and
   `main`. The push remote must match the named GitHub repository. This explicit
   call pushes only the prepared proposal branch and opens a **draft** PR using
   the operator's configured Git identity and authenticated `gh` CLI. Retrying
   locates an existing PR. It never merges or grants review status.
5. Run the checks and semantic review below against the candidate source before
   accepting the PR. A draft's generated checklist starts with validation
   **not run**. An unavailable GitHub Actions runner is not successful evidence.
   Run the supplied regression scripts explicitly as well: preparation does not
   register new scripts in the validator's fixed regression list. A maintainer
   must wire them into the appropriate checks before accepting the contribution.

For a JSON proposal saved locally:

```sh
dovetail --home ~/.local/share/dovetail/author --identity author \
  call identity.create --json '{"identity":"author"}'
dovetail --home ~/.local/share/dovetail/author --identity author \
  library submit --json - < contribution.json
```

Use the same home and identity throughout. Setting `DOVETAIL_HOME` and
`DOVETAIL_IDENTITY` supplies those defaults for the following commands. Replace
`SUBMISSION_DIGEST` with the returned `submission`, then `PREPARED_COMMIT` with
the `commit` returned by preparation:

```sh
export DOVETAIL_HOME=~/.local/share/dovetail/author
export DOVETAIL_IDENTITY=author
dovetail library submissions
dovetail library submission SUBMISSION_DIGEST
dovetail library prepare SUBMISSION_DIGEST
dovetail library export SUBMISSION_DIGEST --artifact patch
dovetail library publish SUBMISSION_DIGEST \
  --expected-commit PREPARED_COMMIT \
  --expected-repository idai-institute/dovetail
```

`submit --json` accepts inline JSON or `-` for standard input. `export` returns
the proposal by default; `--artifact patch` selects the prepared diff. Its JSON
response includes `content`, `complete` and `next_offset`. If incomplete, continue
with `--offset NEXT_OFFSET`; `--limit` sets the chunk size in characters.

`library publish` opens a draft contribution PR. It requires a local source
checkout, a configured Git identity, authenticated `gh` and push access to the
named repository; it does not create a fork automatically. Optional `--remote`
and `--base` default to `origin` and `main`. Maintainers separately use
[`dovetail registry publish`](LIBRARY_REGISTRY.md) to distribute signed library
releases. Neither command implies that proof validation or review has passed.

New submissions cannot claim `human_reviewed`, machine-check success or imported
historical receipts. The authoritative catalog changes only after a reviewed
merge. Adding an entry does not install a new executable runtime profile;
`library.show` continues to disclose runtime availability separately.
Proposals and prepared worktrees live under the operator's private Dovetail home.
If preparation fails partway through, its worktree is retained for inspection;
it cannot be silently overwritten on retry.

### Author and validate the sources

1. State the claim and its boundary before writing the entry. Identify the
   players, observations, adversary, scheduler, probability law, horizon, bounds
   and external assumptions that matter. Link the exact Lean propositions.
2. Add the model or reusable theorem under `Dovetail/` and import every new
   production module in `Dovetail.lean`. For a protocol certificate, add its
   manifest under `protocols/`, including requirement names and scope notes.
   A certified template must copy that manifest exactly, including assumptions.
3. Add a regression that distinguishes the intended claim from a plausible
   weaker or incorrect interpretation. When appropriate, include a failure
   witness outside the stated bounds. Reuse existing infrastructure and fixtures.
4. For a request template, provide a concrete fixture in
   `tests/test_library_templates.py`. It compiles the instantiated specification
   and candidate and checks that the candidate satisfies the sealed request.
   A fixture does not prove correctness for arbitrary future parameters.
5. Update the JSON entry and regenerate the catalog and reference checks:

   ```sh
   python3 scripts/library.py
   python3 scripts/library.py --check
   ```

6. Run the checks below, then stage the intended source and generated files.
   Update the complete tracked checksum inventory before committing:

   ```sh
   git add <intended-files>
   python3 scripts/source_manifest.py --write
   python3 scripts/source_manifest.py --check
   git add source-manifest.sha256
   ```

Keep `check.status` set to `unchecked`: current machine results belong to the
CI evidence for a particular source. Preserve imported receipts under
`historical_checks` with their original provenance. Do not turn a successful
build into `human_reviewed: true`. That field records an actual human review;
name its reviewers and link the approval and reviewed commit in the PR.
Reset the review field when changing the claim, its assumptions or proof scope.

## Checks before review

Run Core validation for every library change, using a fresh directory outside
the checkout for the evidence. On the shared Linux host:

```sh
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py --core --evidence-dir /tmp/dovetail-core-run-1
python3 scripts/validation_evidence.py /tmp/dovetail-core-run-1 --against-worktree
```

The "library: core checks" workflow checks the inventory, metadata, generated
files, exploration, production build, axiom policy, library reference identities
and all concrete request-template fixtures. It does not independently replay the
entire production library or validate every protocol manifest. The evidence marks
those checks `not_run`.

For changes to proofs, protocol behavior, assumptions, certificates or template
claims, also run the full validator before acceptance:

```sh
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py --evidence-dir /tmp/dovetail-full-run-1
python3 scripts/validation_evidence.py /tmp/dovetail-full-run-1 --against-worktree
python3 scripts/documentation.py
python3 scripts/documentation.py --check
```

Run proof commands sequentially and do not edit their inputs while they run.
Choose a new evidence directory for every attempt; existing records are never
overwritten. Local runs can describe edited sources, but their records explicitly
say when those inputs do not match the recorded Git commit. CI uses
`--require-clean`. See the [evidence format](reference/VALIDATION_EVIDENCE.md)
for verification, failure records and trust boundaries.

## Semantic review

The reviewer should record the reviewed commit and affected entry IDs in a PR
review comment. Use concrete declaration names and explain any accepted boundary.
Machine checks cannot complete this review on a person's behalf.

| Review question | Evidence to inspect |
|---|---|
| Does the prose say exactly what the theorem proves? | Expand the definitions behind each referenced declaration; check quantifier order, initial states and reachable executions |
| Is the result substantive? | Check premise consistency, nonempty domains, reachability and witnesses; look for a desired conclusion hidden in an assumption |
| Does the adversary match the claim? | Corruption bounds, adaptive choices, coalition and identity scope, private memory, information available before each action |
| Is the execution model sufficient? | Scheduling and fairness, retries and identifiers, concurrency, termination, time horizon, crash and persistence behavior |
| Are privacy and incentives scoped correctly? | Observer/transcript, adjacency and randomness; utilities, transfers, abstention and allowed deviations; unilateral versus coalition guarantees |
| Are external premises visible? | Primitive contracts, cryptography, authentication, storage, RNG, prices/liquidity and links from model behavior to executable code |
| Do the manifest and template preserve the claim? | Exact requirement propositions, assumption packages, sealed requester identity, parameter ranges, fixture coverage and executor boundaries |
| Can a weaker interpretation slip through? | A meaningful negative regression or boundary witness, alongside the positive proof |
| Is the evidence for this source? | Commit, input fingerprint, toolchain/lockfile, completed check axes and log hashes; distinguish current runs from historical receipts |

Approval should identify the claim and its limitations in plain language. Request
changes when the prose overstates the proposition, assumptions are hidden,
dependencies are missing, or the evidence is stale. A model-level certificate
does not establish the truth of external deployment assumptions.

## Merge and release policy

Require the `Core / core` status and a human semantic review for changes to library
claims. Maintainers should configure branch protection to dismiss stale approvals
after new commits. For changes requiring full validation, check a successful full
record for the candidate source before merging; Core alone is insufficient.
GitHub branch protection and reviewer assignments are repository settings and are
not installed by editing these files.

The "library: full validation" workflow runs weekly, on `v*` tags and by manual dispatch. Before a
release, run it on the release candidate and retain the successful artifact and
review links. A tag-triggered check is additional evidence, not a publication gate;
publication remains a maintainer decision after the checks pass.

Use the workflow run and attempt to identify an artifact, and verify the expected
commit from the PR or release candidate. Publish evidence as workflow/release
artifacts, separate from the source checkout. A future search database can index
these versions; source and review changes continue to arrive as PRs.
