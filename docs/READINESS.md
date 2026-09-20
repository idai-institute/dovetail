# Repository readiness assessment

Assessed on 2026-09-20. This assessment concerns the repository and its reproducibility;
it is not an independent mathematical review of every theorem statement or model.

## Verdict

Suitable as a research proof library and a foundation for further formalization,
with the full local validation workflow passing. It is not a deployable protocol implementation
or a general protocol synthesis tool. The README and technical guides already explain
that distinction and document substantial assumptions and remaining proof obligations.

## Verification on 2026-09-20

| Check | Result |
|---|---|
| Original source-manifest verification | All entries matched before edits |
| Official Lean 4.19.0 and pinned dependencies | Installed; all nine revisions match |
| `python3 scripts/validate.py` | Passed every stage |
| Lean build | Passed, with five existing nonfatal linter warnings |
| Axiom audit | 1,972 safe declarations; only the three allowed standard axioms |
| Reference catalog | All 95 references elaborate; regeneration is unchanged |
| Exploration | All 20 cases and composition checks match recorded JSON |
| Certificate generation | All 13 files match |
| Umbrella coverage | All 59 library modules are directly imported |

The proof sources and dependency pins were unchanged during this assessment. The
initial archive is preserved in commit `5738ad3`; current build evidence and the
updated source manifest accompany the documentation changes. See `../VALIDATION.md`.

## Strengths

- Lean and mathlib are pinned, with a complete Lake dependency lockfile.
- The library includes reusable semantic definitions, proof rules, twenty worked topics,
  and both positive results and explicit counterexamples.
- Finite certificates are checked against Lean transition functions. JavaScript results
  are supplementary rather than trusted logical evidence.
- The audit traverses dependencies of safe Dovetail declarations and rejects unexpected
  axioms, including proof holes. The named-reference catalog checks 95 references.
- The existing scope documentation distinguishes definitions, reusable theorems,
  bounded examples, and implementation obligations unusually clearly.
- A baseline Git commit preserves the original archive and validation evidence.

## Gaps before a maintained public release

1. **Automated validation:** no CI configuration is included. Run the full validation
   command on proposed changes, and add CI before relying on ongoing repository health.
   Include catalog regeneration and source-manifest verification; the current combined
   validator does not perform either check.
2. **License decision:** no license file or package license declaration is supplied.
   The owner should choose and add one before publishing the project for reuse.
3. **Maintenance policy:** supported platforms and minimum Python/Node versions, API
   stability, release procedure, and contribution expectations are not established.
   The pinned local setup is now documented in `DEVELOPMENT.md`.
4. **Coverage discipline:** the audit roots are safe declarations in the `Dovetail`
   namespace imported by `Audit.lean`. New modules must be imported into the umbrella;
   the audit does not automatically prove that every file or namespace is covered.
5. **Validation ergonomics:** validation captures subprocess output until each stage
   exits, stops at the first failure, and overwrites tracked logs. It has no timeouts.
   Several finite examples disable Lean heartbeat limits, so expensive edits can run
   for a long time. These are workflow limitations, not evidence of unsound proofs.

## Boundaries before real-system assurance

Real cryptography, TLS parsing, authenticated storage, hardware behavior, clocks, and
escrow need separate realization/refinement arguments. A passing kernel audit says
that the checked conclusions follow from their premises; it does not certify those
premises against a deployment. Further formalization includes the documented CAS
history-linearizability proof, general drift results, continuous Bayesian conditioning,
belief-based sequential equilibrium, and unbounded identity creation. See
`STRESS_TESTS.md` and `EXTENSIONS.md` for exact theorem scopes.
