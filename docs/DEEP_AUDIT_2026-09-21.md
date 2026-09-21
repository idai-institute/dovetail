# Deep proof and verifier audit, 21 September 2026

Audited baseline: `f7444eb`, with the reporting-integrity repairs described
below applied in the same audit series. The intended semantics are taken from
[ORIGINAL_FORMALIZATION.md](ORIGINAL_FORMALIZATION.md). The review covers the
shared semantic layers, protocol DSL, assumption system, all 22 manifests, the
229 production Lean modules (22,040 lines), and the command-line verification
path.

## Result

No false mathematical certificate, unfinished production proof, custom domain
axiom, or kernel bypass was found. Production declarations depend only on the
standard Lean axioms permitted by the project: `propext`, `Classical.choice`,
and `Quot.sound`. Domain assumptions remain ordinary typed propositions passed
as explicit theorem arguments. They are not Lean axioms.

The audit did find three verifier/reporting defects. Two were demonstrated with
hostile target modules and could cause the command-line verifier to accept or
report the wrong thing. The third could leave generated reports looking current
after a change to verifier policy or a manifest. All three are repaired.

| ID | Severity | Finding | State |
|---|---:|---|---|
| V1 | High | Target pretty-printer extensions could falsify decoded requirement and assumption metadata. | Fixed in `68272c0`. |
| V2 | High | Target command macros could intercept generated audit commands and forge their output. | Fixed in `f7444eb`. |
| R1 | Medium | Report fingerprints omitted the verifier and protocol manifests. | Fixed in this audit. |
| C1 | Medium | Structural decoding rejected package composition through `List.dedup`. | Fixed in this audit. |

## V1: metadata was decoded through target-controlled presentation

The former verifier reduced metadata declarations and parsed their printed Lean
syntax. A target module could register an `app_unexpander` for `List.cons`, alter
how that expression printed, and hide a requirement's dependency on a banned
assumption. A hostile regression module reproduced acceptance of such a claim.

The verifier now traverses the normalized Lean expression structurally. It
recognizes the expected constructors and literals without invoking target
pretty-printers. Hostile-unexpander tests cover the original exploit, including
the `hardware/no-rollback` policy case.

## V2: the generated verification module shared the target syntax environment

The former command-line path generated a Lean module that imported the target
and then issued `run_cmd Dovetail.Verification.Metadata.emit...` commands. Lean
command macros declared by the target could match those commands first and emit
forged JSON. This was reproduced in a hostile module.

The verifier is now a precompiled executable whose source environment does not
import target syntax. It loads the target `.olean` as data with extensions
disabled, resolves the exact bundle, certificate, assurance, and audit
declarations, checks their types and definitional attachments, recursively
collects axioms over those roots, and only then decodes normalized metadata.
Target macros, delaborators, command elaborators, initializers, and pretty-printer
extensions therefore cannot rewrite the post-compilation audit. Regression tests
also cover wrong declaration types, a certificate attached to the wrong bundle,
forged axiom output, and `sorryAx`.

## R1: report freshness did not cover every verification input

The source digest used by protocol reports and the generated catalog covered
Lean sources and the Lake configuration, but omitted `scripts/dovetail.py` and
`protocols/**/*.json`. A report could consequently be treated as fresh after a
change to verification policy, manifest schema, selected assurance, or selected
audit.

Both digest implementations now hash the verifier, every protocol manifest, all
Lean sources, `lean-toolchain`, and `lake-manifest.json` in the same stable order.
Each accepted report also records the exact manifest SHA-256. The verifier reads
the manifest before compilation and checks its bytes again after verification,
so a concurrent manifest change cannot produce a report that ambiguously mixes
two inputs. Documentation generation validates both fingerprints.

## C1: package composition produced opaque decision terms

The complete validation found that `AssumptionPackage.combine` implemented
membership with `List.dedup`. Kernel normalization exposed `List.foldr` followed
by `Decidable.rec`, so six valid reliable-broadcast policy checks were rejected.
This was a rejection of valid verification, not an acceptance bypass.

Composition now concatenates member lists and requires the caller to prove that
the result has no duplicates. The trusted decoder can inspect that transparent
structure without executing target equality code. All 11 reliable-broadcast
checks pass after the change.

## Mathematical and semantic review

The review rechecked the arena and controller semantics, coalition controllers,
history/trace predicates, program/process/refinement/realization DSL, asynchronous
scheduling and fairness, recovery and composition, reliable broadcast,
differential privacy, combinatorial VCG, shared-infrastructure coalition results,
and the Bitcoin execution, supply, network, race, and common-prefix layers.

No proof replaced a promised positive property with `True`, derived a result
from an inconsistent premise package, or hid a protocol premise in a Lean axiom.
Named requirements still need semantic review because their English labels are
metadata; the checked proposition is authoritative. The current manifests were
reviewed against that distinction.

The following are material model boundaries, but do not invalidate the stated
theorems:

- assumption-package predicates constrain explicit premises; they cannot ban a
  modeling choice already built into a transition or observation function;
- hardware observation and integrity packages do not by themselves prove
  execution privacy;
- the sealing primitive is an integrity abstraction and exposes a plaintext
  membership oracle, so it is not a confidential-storage primitive;
- concurrent scheduling selects installed code and is not an arbitrary program
  replacement model;
- auction privacy, timed progress, and incentive results use explicitly different
  execution scopes, joined only where a theorem states the needed assumptions;
- the Bitcoin IID mining-race theorem is separate from the node/network and
  common-prefix models, and cryptographic hardness and implementation
  correspondence remain external boundaries;
- the strongest shared-infrastructure coalition theorem uses its stated fixed
  utility type and no-side-transfer scope; narrower served-set results have their
  own statements.

## Trust boundary

The isolated audit backend protects verification after a target has compiled.
Compiling arbitrary Lean source is itself a code-execution trust boundary: Lean
metaprograms can perform I/O with the invoking user's permissions. The current
repository source was reviewed and contains no compile-time I/O payload, but the
CLI is not an operating-system sandbox for hostile source compilation. A service
that accepts untrusted Lean projects must compile them in a separate OS sandbox.

## Validation

The resource-limited full validator passed all 229 modules, 22 manifests, 361
named requirements, the CLI hostile-module suite, and the recursive audit of
9,830 safe Dovetail declarations. Exact results are recorded in
[VALIDATION.md](../VALIDATION.md) and the checked-in audit output.
