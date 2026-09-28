# Terra/LUNA historical model — experimental

[Read the model, observations, and conditional proof argument](docs/TERRA_HISTORY.md).

The executable market projection covers historical swap arithmetic, fees and
oracle rewards, virtual-pool recovery, and the shutdown regime. The derived
dataset summarizes 235,710 UST-to-LUNA swaps with Anchor flows and venue prices.
The Python tests pass. **The Lean drafts have not been compiled or audited** and
are excluded from production imports, certificates, and theorem counts.

From the repository root:

```sh
python3 -B experiments/terra-history/tests/test_terra_history.py
python3 -B experiments/terra-history/scripts/terra_history.py
```

The report is also saved in [review/terra-history.json](review/terra-history.json).
See [data attribution](tests/fixtures/terra/README.md) and the
[pinned source manifest](tests/fixtures/terra/code-sources.json).

Once the current host proof invocation finishes, run:

```sh
python3 -B experiments/terra-history/scripts/check_lean_draft.py
```

This checks for an existing proof invocation before launching the repository's
2 GiB limiter. It compiles a temporary file outside the checkout and audits the
draft declarations' logical axioms; it does not change production modules. The
check has not been run past its busy-host preflight. A passing future run would
still not verify the historical behavioral/liquidity premises or Go refinement.
