# Publication and release procedure

This procedure prepares a public experimental release. It does not authorize a
visibility change, history rewrite, deletion of records, or publication of an
advisory. The repository remains private until the owner chooses to publish it.

## Material requiring a publication decision

| Material | Required disposition |
| --- | --- |
| `audits/google-doc-audits-2026-10-12/` | Confirm permission for reviewer discussions, assignments, formatting and source-document links; retain attribution |
| `audits/evidence/` and historical audit branches | Review external authorship, screenshots, logs and draft claims; preserve approved evidence or archive it privately |
| `review/` and workflow artifacts/logs | Review personal host paths, metadata and disclosures; distinguish historical results from current guarantees |
| `experiments/terra-history/` | Preserve dataset credit and provider boundaries; keep unchecked Lean drafts outside production claims |
| Third-party code, vectors and copied text | Preserve each license/notice and confirm redistribution rights; the first-party license cannot grant another author's rights |
| All branches, tags and Git history | Review old copies as well as the current tree; a deletion commit does not remove historical material |

Record the owner/reviewer, reviewed commit and disposition for each category in
the release PR. A scanner finding no credentials does not establish consent to
publish reviewer text or data. Do not rewrite or delete historical evidence merely
to make a scan green. If material must remain private, agree a preservation and
publication approach before changing repository visibility.

GitHub makes Actions history and logs visible when a private repository becomes
public. Review those records and any retained artifacts before the change; see
[GitHub's visibility guidance](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/managing-repository-settings/setting-repository-visibility).

## Secret scanning

CI uses checksum-pinned Gitleaks 8.30.1 with its default rules and the narrow
exceptions in `.gitleaks.toml`. Fetch all intended publication refs and scan them:

```sh
git fetch origin --tags
gitleaks git --log-opts=--all --redact=100 --report-format=json --report-path=/tmp/dovetail-secrets.json .
GITLEAKS_BIN=/path/to/gitleaks python3 tests/test_secret_scan.py
```

Keep reports outside the checkout. The exception covers only the exact public
BIP341 test-key values in the pinned wallet fixture under the generic API-key
rule. It does not ignore the entire fixture, all cryptographic keys, or a commit.
The regression checks that a different key in that fixture is still detected.
These values were compared byte-for-byte with `bitcoin/bips` commit
`200f9b26fe0a2f235a2af8b30c4be9f12f6bc9cb` before being classified as public vectors.

The November 24 local scan covered 135 commits reachable from the then-fetched
refs and found only those 14 published test-key values. This is a dated result,
not a perpetual clearance or a scan of GitHub logs, artifacts and other services.
Repeat the scan for the final publication refs. Review novel findings privately,
and rotate any actual exposed credential before addressing retained copies.

## Repository settings and release evidence

1. Settle licensing and the material dispositions above. Preserve the design
   reference and the distinction between production and experiments.
2. Obtain successful Core, relevant Rust/docs checks and full validation for the
   exact release candidate. Verify the source-bound receipt and retain its logs
   as release assets. Record human semantic review separately.
3. Apply and verify the [maintainer/branch-protection policy](../MAINTAINERS.md)
   when the repository plan permits it. This includes required checks and stale
   approval dismissal. Do not mark catalog entries human-reviewed automatically.
4. When the owner makes the repository public, immediately enable private
   vulnerability reporting, verify the reporting link in [SECURITY.md](../SECURITY.md),
   and enable available secret scanning/push protection. GitHub repository
   security advisories support private coordination and later publication;
   [availability and behavior](https://docs.github.com/en/code-security/concepts/vulnerability-reporting-and-management/repository-security-advisories)
   should be checked at that time.
5. Publish a tagged experimental release only after the candidate checks pass.
   Include the exact compiler/dependency pins, supported imports, known proof
   boundaries, change notes and downloadable evidence. A tag-triggered workflow
   is additional validation, not a gate that retroactively authorizes a release.

Do not publish a security advisory merely because the reporting infrastructure is
being configured. Actual disclosures need a confirmed issue, affected versions,
coordinated remediation and a deliberate publication decision.
