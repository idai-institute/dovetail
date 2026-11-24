# Validation record

## Latest completed full validation

The [November 22, 2026 hosted run](https://github.com/idai-institute/dovetail/actions/runs/45016664162)
passed on commit `9a8f619a5fbb01a98c99a3be6515be81b04e965f`, using Ubuntu
x86_64, Lean 4.34.1 and the pinned dependencies. Its formal evidence was downloaded
and verified against that exact source on November 23. It is evidence for that
commit, not a claim that later changes have been validated.

| Check | Result |
| --- | --- |
| Production build and umbrella | 324 modules passed |
| Axiom audit | 15,948 safe declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| Independent kernel replay | 15,833 unique declaration names; 15,934 stored entries |
| Protocol certificates | 41 manifests, 515 named requirement checks |
| Regressions, tutorials, demos and checker tests | Passed |
| Library catalog | 48 entries and 94 Lean references; concrete request templates passed |
| Native Rust and WebAssembly | All configured compiler, protocol, web and browser-runtime steps passed |

The formal receipt records `profile: full`, `status: passed`, stable source
inputs, and successful metadata, build, axiom, reference, template, regression,
kernel and certificate checks. Its input inventory SHA-256 is
`1567329f041593c66e43464ef6d804027f9557a2014bfb656eadbb0cef23733e`.
The protocol proof-source fingerprint is
`ab49827753682f58ef9fdeaf649db75c1251cb1b949fcca5b2312aff97f29a67`.

## Retrieve and verify the evidence

Choose a new directory outside the checkout. From the validated commit, run:

```sh
gh run download 45016664162 --repo idai-institute/dovetail --name full-evidence-9a8f619a5fbb01a98c99a3be6515be81b04e965f-45016664162-1 --dir /tmp/dovetail-full-45016664162
python3 scripts/validation_evidence.py /tmp/dovetail-full-45016664162 --against-worktree --expect-commit 9a8f619a5fbb01a98c99a3be6515be81b04e965f
```

Artifact availability depends on GitHub's retention period and repository access.
Release maintainers should retain the successful receipt and logs with the release.
The separate `validation-reports-9a8f619a5fbb01a98c99a3be6515be81b04e965f-45016664162-1`
artifact contains the regenerated human-readable reports. See the
[evidence format and trust boundary](docs/reference/VALIDATION_EVIDENCE.md).

The formal receipt does not cover the subsequent native Rust/WebAssembly steps;
the linked workflow records those separately. The Hax/Aeneas interpreter extraction
under Lean 4.31 remains a separate, historically validated project described in
[rust/VALIDATION.md](rust/VALIDATION.md). Human semantic approval and deployment
assumptions are not established by a successful machine check.

## Other checks and limits

The [November 17 Core run](https://github.com/idai-institute/dovetail/actions/runs/43998389198)
passed its validation, evidence verification and artifact upload, but the overall
job failed when cache compression exhausted the runner's disk. It is a failed job,
not a green Core status. The November 22 full run completed successfully.

The repository models mathematical executions. Bitcoin algorithm correspondence
and network settlement, native compiler/runtime boundaries, and external substrate
assumptions remain as documented in the [readiness assessment](docs/audits/READINESS.md)
and [verification guide](docs/audits/VERIFICATION.md). Experiments are excluded from
production imports, certificates and proof counts.

Use [development instructions](docs/DEVELOPMENT.md) to repeat the checks. Local
proof commands on the shared Linux host must use the unchanged resource limiter,
one invocation at a time. A documentation edit does not revalidate a proof.

## Historical evidence

[Earlier validation records](review/validation-history.md) retain the November 15
integration and October/September snapshots, including interrupted runs and their
precise scope. The [evidence index](review/README.md) distinguishes maintained
reports from historical audit material. The generated [protocol catalog](docs/reference/PROTOCOL_CATALOG.md)
is navigation; exact theorem statements remain the mathematical claims.
