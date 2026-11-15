# Sybil-resistance autoresearch: agent instructions

You are running an autonomous research loop. The goal is to find mechanisms that
**provably** satisfy Sybil (false-name) resistance while losing as little welfare
as possible. Lean has the final word. A Python pass is evidence, not proof.

## The fixed parts (do not edit during a run)

| File | Role |
|---|---|
| `Dovetail/Properties/Sybil.lean` | The specification. `FalseNameProof`, `FalseNameProofWithin`, `CoalitionFalseNameProof`, and the alias-count reduction `falseNameProofOn_of_within`. |
| `Dovetail/Mechanisms/SybilMoulin.lean` | Lean interpreter for the share-table family, plus soundness of its finite checks. |
| `domain.py` | The harness: exact integer falsifiers for every requirement and the objective. |
| `certify.py` | Emits a Lean certificate for a table and checks it under the build limiter. |

If you think the harness or spec is wrong, stop and report it. Never weaken it
to make a candidate pass.

## The editable part

Write new candidates in `candidates/<name>.py`. A file defines either

* `TABLE = [...]`: a share table, so the per-identity price with `s` served identities is `TABLE[s-1]` (constant tail), or
* `def mechanism(bids: list[int]) -> list[tuple[bool, int]]`: any anonymous mechanism, giving (served, payment) per identity.

Free-form mechanisms can be scored and falsified, but they cannot be certified
until a Lean interpreter for their family exists. Adding one is a legitimate
research step: write the Lean module and a soundness theorem in the style of
`SybilMoulin.lean`.

## The loop

```
LOOP:
  1. Read results.tsv and best.json. Look at the counterexamples (the `note`
     column): which attacks keep killing candidates?
  2. Form a hypothesis ("charging the full cost to a singleton blocks the
     dilution attack; maybe the 3-identity share can drop when aliases cost c").
  3. Write candidates/<name>.py.
  4. python3 search.py module candidates/<name>.py [--extra-cost c] [--coalition]
  5. If it passes and beats best.json for that cost:
       python3 certify.py --from-best <c>
     It runs Lean through the resource limiter, one invocation at a time.
  6. Keep it only if Lean succeeds. A memory-limit kill (exit 137) is a
     failure: shrink the certificate. Do not raise the memory budget.
  7. For broad parametric sweeps, hand off to the automated proposer:
       python3 search.py table --iters 3000 --sweep-costs 0 2 4 6
  8. Append a one-line conclusion to NOTES.md: hypothesis, result, attack.
```

Never stop to ask whether to continue. Stop when the stated budget runs out.

## Objective and constraints

* Must pass: no deficit, unilateral false-name-proofness (which implies IR and
  strategyproofness). With `--coalition`, also strong-Pareto resistance for pairs.
* Maximize `efficiency`, the mean over n = 1..4 of E[welfare] / E[first best]
  for iid uniform integer values. Tie-break on lower `surplus`.

## Honesty rules

* Lean claims are bounded: values and bids 0..12, at most 2 other identities,
  and at most K aliases. The exception is a certificate that also proves
  `false_name_proof_all_aliases`, which covers every alias count. Report the
  bounds every time.
* A Python pass that Lean did not check is a *candidate*, not a theorem.
* Results under `experiments/` are not production results (see AGENTS.md).
