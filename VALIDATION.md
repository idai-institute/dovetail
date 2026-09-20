# Validation record

Validated locally on 2026-09-20 on Linux ARM64 using official Lean 4.19.0
(commit `6caaee842e94`), Lake 5.0.0, Python 3.13.5 and Node.js 22.22.1.
The repository pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The semantic repairs are documented in [SEMANTIC_REVIEW.md](docs/SEMANTIC_REVIEW.md).
The original archive remains in Git commit `5738ad3`; the pre-repair setup/docs snapshot
is `58e86c6`.

| Check | Result |
|---|---|
| `lake build` | Passed; all 70 library modules are in the umbrella |
| `lake env lean Audit.lean` | Passed; 2,431 safe library declarations |
| `lake env lean Catalog.lean` | Passed; 104 named proof/boundary references |
| `lake env lean tests/SemanticRegressions.lean` | Passed; 17 theorems, 55 safe regression declarations audited |
| Catalog regeneration | Matches the committed Lean and JSON catalog |
| `node stress/suite.js` | All 20 exploratory cases and composition checks match |
| `python3 stress/generate_certificates.py` | All 13 finite-certificate sources match |
| `python3 scripts/validate.py` | Passed; coverage/freshness/build/audit/regression workflow |
| Allowed axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Unfinished proofs / additional logical axioms | None in audited declarations or dependencies |

The five baseline nonfatal linter warnings concern unused section instances and tactic
sequencing. The semantic regressions include negative witnesses for changed decisions,
effects after abort, unpublished blame, unrelated interim utilities, tied history events,
empty environment classes, active probing, unsolicited ownership transfer, and an
unissued handshake. Positive witnesses cover a legal sequential history, an issued
handshake, private tape retention, auction abstention and binding retry/abort semantics.
A stalling-service witness makes the auction's progress premise explicit.

The checked-in CI workflow has not yet been executed on the remote hosting service.
Its presence is not evidence of a successful x86_64 CI run. See
[local setup](docs/DEVELOPMENT.md#local-installation-on-the-assessment-machine) and
[readiness](docs/READINESS.md) for installation and remaining scope.

The audit recursively visits the dependencies of all safe declarations in the Dovetail
namespace. This includes helper definitions and theorems, with shared dependency
traversals memoized. Lean-generated unsafe compiler implementation stubs are not
logical declarations available to proofs and are excluded as audit roots. They are
not whitelisted as dependencies: any nonstandard axiom reached from a safe declaration
causes the audit to fail. No hand-written unsafe or partial definitions occur in the
Dovetail source.

The original 2026-09-14 build used the official Lean binaries and kernel without
modification. That execution environment exposes `/proc/self/exe` but restricts numeric process paths;
a local application-path compatibility shim redirected the current process's own
executable-path lookup to `/proc/self/exe`. It did not change Lean's logical code,
proof checking, or imported mathematics. Normal Linux installations do not need it.

The archive includes `audit-output.txt`, `build-output.txt`, `catalog-output.txt`,
the exploratory results, and a SHA-256 manifest of Lean source, configuration,
scripts and documentation. These results apply to those sources and the stated dependency
versions. The assumptions and unproved implementation obligations are documented in
the README.


Finite decision proofs use `decide` or `decide +kernel`; no `native_decide` is used.
The latter option requests kernel reduction and does not introduce a native-code
correctness axiom. Small existing linter warnings about unused section instances or
unnecessary tactic sequencing are nonfatal; there are no proof holes.

A proof concerns the Lean model and its explicit premises. Passing the audit does not
establish that a physical TEE, a deployed blockchain, or a TLS library realizes an ideal
primitive. The remaining realization and generalization obligations are recorded in
`docs/STRESS_TESTS.md` and `docs/EXTENSIONS.md`.
