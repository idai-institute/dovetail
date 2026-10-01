# Working on Dovetail

## Proof-build resource limits

This shared Linux development host has experienced terminal OOM kills during
unbounded Lean certificate compilation. Use the checked-in process-tree limiter
for all local proof builds and checks, including Python commands that invoke Lean:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 Audit.lean
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/bitcoin-consensus.json --model-only
```

Run one build/check invocation at a time. Do not automatically increase the 2 GiB
budget, enable swap, or retry without the limiter after a resource failure.
If the systemd scope cannot be created, diagnose that failure before proof work.
Do not terminate unrelated terminal, editor, or Lean processes. Do not modify
source inputs while a command that may build them is still running.

The runner is a local Linux/systemd host tool; it does not change the portable
library or the CI environment. See `docs/DEVELOPMENT.md#build-resource-limits`.

## Proof boundaries

Unverified sources under `experiments/` are excluded from production imports,
certificates and proof counts. Do not describe them as established theorems.
Every production module under `Dovetail/` must be imported by `Dovetail.lean` and
pass the repository's axiom audit. Preserve `docs/ORIGINAL_FORMALIZATION.md`.
