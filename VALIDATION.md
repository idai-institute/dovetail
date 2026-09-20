# Validation record

Validated on 2026-09-14.

| Check | Result |
|---|---|
| Lean | 4.19.0, official Linux release, commit `6caaee842e94` |
| mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| `lake build` | Passed |
| `lake env lean Audit.lean` | Passed: 1,972 safe Dovetail kernel declarations |
| `lake env lean Catalog.lean` | Passed: all 95 named proof/boundary references |
| `node stress/suite.js` | Passed: all 20 exploratory cases and composition checks |
| `python3 stress/generate_certificates.py` | Passed: all 13 generated finite-certificate sources match |
| `python3 scripts/validate.py` | Passed: combined build/audit/catalog/exploration workflow |
| Allowed axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Unfinished proofs / additional logical axioms | None in audited declarations or their dependencies |

The audit recursively visits the dependencies of all safe declarations in the Dovetail
namespace. This includes helper definitions and theorems, with shared dependency
traversals memoized. Lean-generated unsafe compiler implementation stubs are not
logical declarations available to proofs and are excluded as audit roots. They are
not whitelisted as dependencies: any nonstandard axiom reached from a safe declaration
causes the audit to fail. No hand-written unsafe or partial definitions occur in the
Dovetail source.

The build used the official Lean binaries and kernel without modification. This
execution environment exposes `/proc/self/exe` but restricts numeric process paths;
a local application-path compatibility shim redirected the current process's own
executable-path lookup to `/proc/self/exe`. It did not change Lean's logical code,
proof checking, or imported mathematics. Normal Linux installations do not need it.

The archive includes `audit-output.txt`, `build-output.txt`, `catalog-output.txt`,
the exploratory results, and a SHA-256 manifest of Lean source, configuration,
scripts and documentation. These results apply to those sources and the stated dependency
versions. The assumptions and unproved implementation obligations are documented in
the README.


The original uploaded project was recovered and its baseline build was checked before
integration. The original core, temporal, game-theory, probability, refinement, channel,
property and assurance-example source files were retained. This revision adds the stress
examples and extension modules, updates the umbrella imports/audit/catalog/documentation,
and advances the package version to 0.2.0.

Finite decision proofs use `decide` or `decide +kernel`; no `native_decide` is used.
The latter option requests kernel reduction and does not introduce a native-code
correctness axiom. Small existing linter warnings about unused section instances or
unnecessary tactic sequencing are nonfatal; there are no proof holes.

A proof concerns the Lean model and its explicit premises. Passing the audit does not
establish that a physical TEE, a deployed blockchain, or a TLS library realizes an ideal
primitive. The remaining realization and generalization obligations are recorded in
`docs/STRESS_TESTS.md` and `docs/EXTENSIONS.md`.
