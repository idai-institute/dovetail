# Maintaining Dovetail

Release coordination: [Samuele Marro (@samuelemarro)](https://github.com/samuelemarro).
Assign a human domain reviewer for changes to protocol guarantees, assumptions
or proof scope, and record the reviewed commit and library entry IDs in the PR.
An automated review is not human semantic approval. Follow
[the contribution workflow](docs/LIBRARY_CONTRIBUTIONS.md).

Require successful `core` and `secrets` checks and one human approval on `main`.
Dismiss stale approvals and require approval of the latest push by someone other
than its author. Resolve review discussions before merging. Rust and documentation
checks run for relevant changes; a path-filtered check must not be configured as
an unconditional required status. Proof and certificate changes also require
full validation of the final candidate, even when Core is green.

The proposed [branch-protection configuration](.github/branch-protection.json)
is a reviewable configuration file; committing it does not change GitHub settings.
After the checks exist and the repository plan supports protection, a maintainer
can apply it with:

```sh
gh api --method PUT repos/idai-institute/dovetail/branches/main/protection --input .github/branch-protection.json
```

Verify the required check names against the actual runs before applying. GitHub
currently rejects rules/protection configuration for this private repository's
plan. Publication or a suitable plan is needed; this file does not change either.

For releases, follow [the publication procedure](docs/PUBLICATION.md), retain full
evidence for the exact release commit, and publish an experimental release with
its API boundaries. Keep the original formalization and third-party attribution.
Move future generated reports to CI/release artifacts while retaining concise
source-controlled indexes and maintained regression witnesses.
