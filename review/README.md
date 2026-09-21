# Semantic review evidence

`legacy-counterexamples.lean.txt` and `semantic-counterexamples-output.txt` record
seven witnesses against the pre-repair API at commit `58e86c6`. The source is saved
as text because its old predicate signatures deliberately no longer compile against
the repaired library. The original formalization supplied by the owner is now in
`docs/ORIGINAL_FORMALIZATION.md`.

`SemanticCounterexamples.lean` is a compatibility pointer to the replacement suite.
Run current checks with:

```sh
lake env lean tests/SemanticRegressions.lean
```

Full validation runs those regression theorems and their dependency-closure axiom audit.
See `docs/SEMANTIC_REVIEW.md` for the historical findings and current repair status.

## Bitcoin continuation

The implementation checkpoint is `1021db9`, following separate commits for UTXO
burn accounting and wire decoding. `bitcoin-continuation-validation.txt` records
the complete workflow, and `bitcoin-continuation-kernel.txt` records the imported-
proof kernel recheck with `-t0 -j2`. The older `bitcoin-full-validation.txt` and
`bitcoin-kernel-output.txt` remain evidence for the preceding checkpoint.
See [the Bitcoin audit](../docs/BITCOIN_AUDIT.md) and [validation record](../VALIDATION.md)
for the scope, exact statements and remaining gaps.

## Multi-unit auction research

`multi-unit-validation.txt` records the complete 243-module workflow, including
the new audited regressions and all existing protocol checks.
`multi-unit-kernel.txt` records the imported-proof kernel recheck with `-t0 -j1`.
Both passed under the 2 GiB process-tree limit, auditing 10,276 safe declarations.
The [research guide](../docs/research/MULTI_UNIT_AUCTIONS.md) explicitly separates
the proved fixed-range lower bound from the unresolved unrestricted DSIC problem.
