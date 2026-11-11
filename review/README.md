# Current verification evidence

- [audit-followup-2026-10-01.md](audit-followup-2026-10-01.md): requester-owned
  specifications, default-deny assumption policy, nonvacuity, private-memory
  incentives, and operational continuation/counterfactual properties.

- [bitcoin-mining-validation.md](bitcoin-mining-validation.md): connected finite
  mining growth, the 267-module library audit, replay of all three new modules,
  and the 70-requirement Bitcoin certificate. The full-workflow logs below retain
  their preceding 264-module snapshot.

- [stablecoin-validation.md](stablecoin-validation.md): scoped Terra/stablecoin
  validation, full-library axiom audit, and replay of all six new modules.
- [bitcoin-proof-validation.md](bitcoin-proof-validation.md): focused validation
  of Script-number roundtrips and transaction-level Taproot authorization.

- [validation.txt](validation.txt): complete resource-limited validation workflow.
- [kernel.txt](kernel.txt): module-by-module reconstruction of every production
  declaration in fresh kernel environments.

The [validation record](../VALIDATION.md) states the checked revision's scope,
counts and limits. [Verification and semantic boundaries](../docs/audits/VERIFICATION.md)
consolidates the current findings; [the Bitcoin audit](../docs/bitcoin/BITCOIN_AUDIT.md)
records its additional implementation boundaries.

The maintained witnesses from earlier audits are in
[SemanticRegressions.lean](../tests/SemanticRegressions.lean) and
[BoundaryRegressions.lean](../tests/BoundaryRegressions.lean). Both run in the full
validator. The latter checks hardware leakage, sealing and stateless scheduling
boundaries that should not be mistaken for stronger primitive guarantees.
[ParticipatoryBudgetingRegressions.lean](../tests/ParticipatoryBudgetingRegressions.lean)
adds invalid-genesis and forgotten-ledger witnesses, including actual DSL traces;
the public-budgeting guide records the separate profitable-reporting boundary.

Historical reports, intermediate logs, failed experiments and pre-repair
counterexamples are preserved in Git at `c0ee316`. For example:

```sh
git show c0ee316:docs/DEEP_AUDIT_2026-09-21.md
git show c0ee316:review/legacy-counterexamples.lean.txt
git show c0ee316:experiments/bitcoin-secp/README.md
```

Refresh the current logs from the repository root, running one command at a time:

```sh
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py > review/validation.txt 2>&1
python3 scripts/resource_limited_run.py -- python3 scripts/kernel_replay.py > review/kernel.txt 2>&1
```

A log is evidence only if its command completed successfully. Failed or partial
runs must not be described as validation passes.
