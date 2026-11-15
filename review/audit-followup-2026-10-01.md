# Semantic audit follow-up, 2026-10-01

This record covers the fixes for audit issues 1–3, 7 and 9. The designs for issues
4, 5 and 8, and the inventory for issue 6, are in
[Verification and semantic boundaries](../docs/audits/VERIFICATION.md). Those proposed
architectural extensions are not claimed as implemented here.

## Changes checked

- A requester can seal a `Verification.Specification` before synthesis. The
  verifier pins its local source and compiled dependency closure and matches the
  candidate's exact requirement list. `check-request` requires an independently
  supplied digest and proof-body replay. Ordinary self-declared checks are
  explicitly identified. Specification adequacy and model/interface constraints
  still require review.
- Assumption policies deny domain premises by default. Explicit allow flags grant
  premises; bans override grants. `--model-only` selects no external conditional
  claims and still checks declared certificate dependencies. This does not claim
  to detect circular or physically unjustified premises syntactically.
- Contract satisfaction requires a feasible run. Byzantine and complexity run
  families must be nonempty. Availability/censorship properties over an advertised
  request domain require reachable triggers; conditional per-trace predicates
  still permit quiet traces.
- `Model.Incentive` uses randomized private-memory deviations. The shared sealed
  mechanism and auction proofs instantiate that property, including actual
  honest execution payoffs and summability for attacks. Current-view Nash remains
  separately named `ViewIncentive`; the auction requirement formerly named
  `incentives/actual-execution-Nash` is now `incentives/current-view-Nash`.
- `RankedGame.SubgamePerfect` evaluates actual terminating transitions. The
  assurance protocol proves agreement with its continuation payoff tables and
  retains its equilibrium characterization and all-decline counterexample.
- Counterfactual accountability identifies inclusion-minimal honest-baseline
  repairs of executions, requires a nonempty answer on violations, and cannot
  blame an all-honest run. An unrepairable violation is rejected. A positive
  one-participant example establishes that the definition can be satisfied.
- The unrestricted payoff interface formerly called `KTResilient` is now
  `Schemas.KTIncentiveBound`. It is an abstract schema, not an operational theorem
  about joint rational/Byzantine attacks. No production proof used the old name.

## Validation scope

All proof commands used `scripts/resource_limited_run.py`: 2 GiB aggregate
memory, no swap, two cores' CPU quota and one Lean worker. Commands ran
sequentially. No compiler or dependency version changed.

The completed full build contains 268 production modules, each imported by the
umbrella. The production axiom audit passed for 11,634 safe declarations, with
only `propext`, `Classical.choice` and `Quot.sound` permitted. All 18
`tests/*Regressions.lean` files passed; the new audit file contains ten boundary
and positive-witness theorems and audits its own declaration dependencies.

The 34-case CLI suite passed, including unsupported axioms, wrong declarations,
hostile target syntax/metadata, unchecked proof bodies, and default-deny/explicit
allow/ban policy decisions. The requester-specification suite passed a real
`check-request` replay and rejected a same-label `True` requirement, a copied
specification name without the defining import, changed transitive sources,
incorrect/missing digests, and an orphan local compiled module outside replay.
Candidate-only revisions remained permitted. All four source-fingerprint unit
tests passed.

The Bitcoin executable checks passed SHA256/genesis vectors, maturity,
conflicting spends and reorganization, plus two package acceptances and two
independent banned-premise rejections. These policy tests now explicitly use
`inspect`: they test metadata policy without repeatedly replaying Bitcoin's large
proof closure under their 120-second per-call deadline. They assert
`proof_body_status: not-replayed`; they do not claim fresh Bitcoin proof replay.

Independent kernel replay passed all 13 changed production modules: 828 stored
root entries, 825 distinct root names, and 2,006 dependency checks with overlap.
This reconstructs each module's safe nonpartial declarations and their Dovetail
dependencies; it is not a fresh replay of every module in the repository. The
[replay log](audit-followup-kernel.txt) records each module and count. Reproduce an
individual check with:

```sh
python3 scripts/resource_limited_run.py -- lake env ./.lake/build/bin/dovetail-audit \
  --module Dovetail.Examples.SealedAuction
```

`Catalog.lean`, `tests/Automation.lean`, and both checked tutorials
(`Quota.lean`, `RetryPayment.lean`) passed as well.

All 25 manifests passed metadata/axiom/policy inspection with explicit
`--model-only`, covering 433 named requirements. Each report was
`inspected`, `proof_body_status: not-replayed`, `specification_status: self-declared`,
and `request_satisfied: false`; no external conditional claims were selected.
The [inspection log](audit-followup-manifests.txt) records the inventory. These
inspections share the final source fingerprint `5f93ef89c5123a253ca2ac6b84e1f7d41a1ee0b8f925f985a2a70a0913677bdb`. They are not
promoted to fresh whole-library proof-replay results.

This is a scoped validation increment. It does not replace the historical
whole-workflow and whole-library replay records in [VALIDATION.md](../VALIDATION.md).
In particular, the generated `protocol-output.json` and protocol catalog retain
that earlier evidence snapshot; their old fingerprint is not a claim about this
source revision. A future full validator run regenerates those reports, using
explicit model-only policy checks rather than automatically granting premises.
