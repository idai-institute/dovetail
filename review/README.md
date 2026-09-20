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
