# Stablecoin validation — 2026-09-28

This is a scoped record for the Terra/stablecoin addition. It preserves the
pre-existing working-tree changes and older repository-wide validation reports.
It does not claim that the complete `scripts/validate.py` workflow was rerun.

Lean-input fingerprint:
`de825326f822f7da45889235ff2990bbb7f9523903562711a85f2fa50155967f`.
The fingerprint includes existing work in the shared checkout, not only this
addition. The manifest report also records its separate manifest digest.

Every proof command ran inside `scripts/resource_limited_run.py` with its
default 2 GiB process-tree memory limit, no swap, and one Lean worker. Commands
ran sequentially. No resource-budget increase or unconstrained fallback was used.

| Check | Result / evidence |
| --- | --- |
| Production umbrella coverage | All 262 production modules imported; six added for stablecoins |
| `lake build` | Passed; [build log](stablecoin-build.txt). Existing unrelated linter warnings remain. |
| `lake env lean -t0 -j1 Audit.lean` | Passed for all 11,332 safe Dovetail declarations; [axiom log](stablecoin-axioms.txt) |
| `lake env lean -t0 -j1 tests/StablecoinRegressions.lean` | Passed; regression dependency audit covered 28 safe declarations |
| `python3 scripts/dovetail.py check protocols/stablecoin.json --json` | Verified 17 requirements with proof-body replay; [certificate report](stablecoin-certificate.json) |
| `dovetail-audit --module MODULE`, for each new production module | All six passed; [full module replay reports](stablecoin-kernel.json) |
| Source review | No `sorry`, `admit`, custom axioms or native-decision proof shortcuts introduced |
| Whitespace, manifest JSON, module index | Checked / regenerated |
| `docs/ORIGINAL_FORMALIZATION.md` | Unchanged |

The six module replays covered 465 module-owned roots in total, including
declarations not selected by the manifest. Per-module counts are 103 (`Terra`),
57 (`Run`), 148 (`Reserve`), 42 (`Collateral`), 98 (`Endogenous`) and 17 (the
example bundle). Dependency counts overlap and must not be summed as unique
theorem counts. The certificate's 17 named requirements are separate from these
declaration counts.

The new v1 manifest intentionally reports assumption policy **not audited**:
there is no v3 deployment assumption package. The equations and explicit
economic/operational premises are documented in
[the stablecoin guide](../docs/guides/STABLECOINS.md). The certificate proves a rational
Terra-like run witness, reserve-ledger solvency and redemption, a conditional
endogenous guarantee, a sharp funding frontier and explicit failures outside
those conditions. It does not prove historical inevitability or an unconditional
market-price guarantee.

The full validator now includes the stablecoin regressions and discovers the
manifest. Global `protocol-output.json`, `VALIDATION.md`, and the generated
protocol catalog retain their earlier snapshot and need the full workflow to
refresh; the current evidence for this addition is linked above.
