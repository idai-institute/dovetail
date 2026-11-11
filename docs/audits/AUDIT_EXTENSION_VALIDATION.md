# Validation of the threat, refinement, executable and privacy extensions

Implementation commits: `a1b435c` and `e5dbf50`. This is a scoped validation record
for the approved extensions to audit issues 4, 5, 6 and 8, including the final
incentive guard and retained inactive-round observations.

## Results

- `lake build` passed. The umbrella covers all **287 production modules**.
- `Audit.lean` passed for **12,445 safe Dovetail declarations**, allowing only
  `propext`, `Classical.choice` and `Quot.sound`.
- All **20 Lean regression files** passed. The extension regression was rerun
  after the final incentive guard and includes rejection of disabled deviations.
- **34 pipeline CLI checks** passed, including rejection of added axioms,
  unfinished proofs, wrong types and unchecked proof bodies.
- Sealed-specification checks passed: replay, relabeling rejection, dependency
  and source pinning, caller digest checks, and candidate revision.
- All **4 source-fingerprint tests** passed.
- The new binary-survey integration test passed, then passed again after the
  final incentive change. It seals the fixed-interface request, kernel-checks
  the candidate, requires `request_satisfied: true`, and rejects a wrong digest
  and substitution of the existing self-declared survey certificate.
- The native executable-fragment example ran: seed 0 returns `false`, seed 1
  returns `true`; each uses one query and charged work 5. Zero fuel returns no
  answer and work 0.
- Independent kernel replay passed for **all 19 new/modified extension modules**,
  covering **812 distinct declaration names** and their dependencies. See the
  [machine-readable record](../../review/audit-extension-kernel.json).

All proof builds/checks used `scripts/resource_limited_run.py`, one invocation at
a time: 2 GiB total process-tree memory, no swap, 200% CPU and one Lean thread.
No resource limit was increased and no unbounded proof build was used.

The replay record's Lean-input SHA-256 is:

```
711da665ab981e0a2476381301261fb8d767035cd518adec217f1072c9a37ffb
```

## Reproduction

The primary commands were:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 Audit.lean
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 tests/AuditExtensionRegressions.lean
python3 scripts/resource_limited_run.py -- python3 tests/test_pipeline_cli.py
python3 scripts/resource_limited_run.py -- python3 tests/test_specification.py
python3 scripts/resource_limited_run.py -- python3 tests/test_source_fingerprint.py
python3 scripts/resource_limited_run.py -- python3 tests/test_audit_extension_request.py
python3 scripts/resource_limited_run.py -- lake env lean --run docs/examples/ExecutableFragment.lean
```

Every `tests/*.lean` file was also checked individually, serially. To replay the
same extension cohort:

```sh
python3 scripts/resource_limited_run.py -- python3 - <<'PY'
import json
import subprocess
from pathlib import Path
record = json.loads(Path('review/audit-extension-kernel.json').read_text())
for report in record['reports']:
    subprocess.run(['lake', 'env', './.lake/build/bin/dovetail-audit',
                    '--module', report['module']], check=True)
PY
```

The new regressions and native example are registered in `scripts/validate.py`.

## Scope

This run includes a full library build and axiom audit, plus kernel replay of the
changed extension modules. It does **not** claim a fresh whole-library kernel
replay or rerun every existing native/demo test. The older `review/protocol-output.json`,
`review/kernel.txt` and generated protocol catalog remain historical records;
their fingerprints were not rewritten to imply current whole-library replay.
`docs/reference/MODULE_INDEX.md` was regenerated independently for current navigation.

The [extension guide](../theory/THREAT_PRIVACY_REFINEMENT.md) distinguishes proved contracts
from remaining modeling/implementation obligations: complete declared ports,
physical oracle/RNG implementations, arbitrary random scheduler laws, and
compilation outside the checked executable fragment. The vault examples separate
attacks and erasure timing; they do not certify full adaptive confidentiality of
the vault against every earlier corruption.
