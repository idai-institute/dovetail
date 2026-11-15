# Remote integration — 2026-11-15

## Preserved baseline

The previously uncommitted audit repairs, economic models, examples, evidence,
and proof explorer were checkpointed at `62f340e75` on
`backup/local-audit-2026-11-15`. The other Bitcoin worktree was not checked out
or edited. `docs/ORIGINAL_FORMALIZATION.md` remains the design reference.

## Remote inputs

- `main` at `522a4b767`: Lean 4.34.1, pinned dependencies, kernel-replay port,
  hosted documentation and the reorganized demos/docs/evidence tree.
- `ccr-0aa87b82-6so98e` at `ee75d1a0a`: variable-identity Sybil specifications,
  share-table interpretation and experimental search/certification tooling.
- `library/proposals` at `4489faa61`: 50 metadata entries and MonotoneCounter.
- `rust-dovetail-compiler` at `045acd3ff`: Rust source/machine semantics,
  native compiler/runtime, operational correspondence, examples and checks.
- `angelo-audit` at `bd8afd470`: all 13 witness sources were already preserved
  byte-for-byte in the two Angelo audit archives under `audits/evidence/`.
  Its complete README is also archived. Current repairs remain in production
  modules and maintained regressions; historical witnesses are not production.

The mining-growth, Lean-upgrade and tidy-tree branches are ancestors of remote
main, so their changes are included through that merge.

## Repairs

- Import the monotone-counter module into the audited umbrella and migrate its
  initial-value theorem to the current StateInvariant interface.
- Accept TABLE-only research candidates; separate coalition and unilateral
  winner files and honor the declared surplus tie-break.
- Generate and validate the library catalog locally, with checked Lean names
  and defining modules. Preserve older receipts as historical evidence; do not
  describe them as current verification or human review.
- Migrate references, template manifests, links and CI wiring across the merged
  semantic repairs and the new directory/toolchain layout.
- Check checksum inventory as well as contents, including newly tracked files.
- Recognize Lean 4.34 module/public/meta/all imports in the provenance guard;
  exclude both audits and experiments from production certificate inputs.
- Require certified library templates to match their protocol manifests exactly,
  including assumptions. Check that namespaces have declarations in their stated
  defining modules.
- Port retained-memory controller and economic-model proofs, the Rust lowering
  and auction proofs, and the Rust axiom auditor to Lean 4.34.1. These ports
  preserve the theorem statements and assumptions.
- The imported monotone-counter receipt names `f1d131d9b`, which does not contain
  its module. Imported receipts are therefore displayed as historical records
  with unverified provenance. The old data-access template validation flags are
  cleared; reference checks do not validate a parameterized template instance.
  Active entries retain imported receipts under `historical_checks`, with the
  legacy current-check flag reset to `unchecked`; CI supplies current evidence.
  Both data-access templates import missing `Dovetail.Exchange` modules and are
  preserved under `library/proposals/`, outside the active catalog. Literal
  template imports now receive a missing-dependency regression check.

## Validation

All stages of the repository validation workflow passed for the integrated tree.
The [workflow transcript](remote-integration-validation-2026-11-15.txt) preserves
the initial run and the successful continuation. The initial run stopped because
Lean 4.34's `norm_num` already closed a regression goal, leaving a redundant
`split_ifs` tactic in `tests/FinalAuditRegressions.lean`. Removing that tactic
preserved the theorem statement. The unchanged validator tail was then resumed
at that test; no production or checker sources changed between the two runs.
This record does not claim that the initial invocation exited successfully.

| Check | Result |
|---|---|
| Production build and umbrella inventory | Passed, all 324 modules |
| Production axiom audit | Passed, 15,948 safe declarations |
| Independent whole-library kernel replay | Passed, 15,833 unique declaration names, 15,934 entries and 48,375 dependency checks with overlap |
| Protocol manifests | Passed, all 41 model certificates and 515 named requirements |
| Library metadata and Lean references | Passed, 48 active entries and 94 reference checks; two incomplete templates remain proposals |
| Catalog and finite-certificate regeneration | Passed, 20 topics and 138 named proof/boundary references |
| Lean regressions, tutorials, demos and Python CLI suites | All workflow stages passed |
| Search, metadata, checksum inventory and provenance regressions | Passed |
| Documentation and updated PDFs | Strict site build and both PDF builds passed |

The [kernel report](kernel.txt) and [protocol reports](protocol-output.json) bind
the model certificates to one production replay and this Lean/checker/manifest
source fingerprint:

`ab49827753682f58ef9fdeaf649db75c1251cb1b949fcca5b2312aff97f29a67`

The regenerated protocol catalog checks that fingerprint and the manifest
inventory. Model verification does not establish external deployment assumptions
or confer human semantic review on the metadata entries.

The [compiled integration log](rust-integration-2026-11-15.txt) records one
instantiated survey template with a matched sealed specification, 21 Rust
compiler/runtime tests with Lean enabled, four channel walkthrough tests, four
web tests, and 625 real WebAssembly executions. The two native runtime unit
tests and the focused Rust audit of 1,296 declarations also passed. Both native
audit executables built successfully under the same resource cap.

The environment is Linux ARM64, Lean 4.34.1, Python 3.13.5, Node 22.23.4, and
Rust `nightly-2026-08-18`. The separately pinned Rust-extraction proof project
under `rust/verification/` retains its historical validation; this run does not
claim to revalidate it under another Lean toolchain.

Proof invocations use `scripts/resource_limited_run.py` with its unchanged
2 GiB process-tree cap, no swap, two-core quota and one Lean worker. Obsolete
4.19 build caches were reclaimed for disk space; the new dependency checkout
is isolated from the previous sources. Experimental Sybil certificates remain
outside production imports, certificates and proof counts.

Local dependencies live on the mounted data volumes: `.lake` points to
`/mnt/HC_Volume_106408095/ax/dovetail-deps/lake-v4.34.1`. The installed Lean
4.34.1 and Rust nightly toolchains are linked from the existing elan/rustup
toolchain directories; their default toolchain selections were not changed.
Rust build outputs and completed native Lean binaries also use local links to
the data volumes. Normal portable
installation commands and the checked-in lockfiles remain the CI interface.
