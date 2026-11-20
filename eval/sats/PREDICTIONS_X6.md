# Round 2b: a goal clause in the spec, the owner's coding harness, and the open checks

Written and committed before any model call of this round. Round 2 (`PREDICTIONS_R2.md`) left four things open:

1. **The proof certified properties, not the goal.** One proved design (X1 P-fable-0, a 9.75 surcharge on winning)
   withholds goods where VCG sells. The owner asked for a branch where the spec carries a goal statement.
2. **Lean authors never used the owner's coding harness** (`pxc.coding`, the workbench: native edit tools, read and
   search over Dovetail, `run_check`). E1-big's "big models do not fix Lean plumbing" was measured in my
   whole-file loop with 8 replies.
3. **The reuse comparison had a broken baseline.** A2A accepted 0/10, each time over the negative-value gap in my own
   honest program.
4. **The fixtures leak.** Per-instance scaling makes the client's full-bundle value exactly 100 on 58/60 instances.

Proposal 2 of the original list (the untrusted executor) stays out of scope, as the owner chose.

## Choices fixed from round-2 data (zero tokens, before any model call)

- **Revenue cannot be a for-all clause.** Each of the 12 round-2 Python designs pays less than VCG on 1 to 15 of
  the 60 fixtures. So "more revenue than VCG" is an average, and it stays the owner's *objective*, measured.
  `native_decide` is forbidden, so a revenue target on named auctions cannot be proved by evaluation either.
- **The goal clause is near-efficiency:** `NearEfficient 5`: on every profile, the chosen assignment's reported
  welfare is within 5 of the optimum (`lean/Dovetail/Exchange/Auction/Goals.lean`, name
  `auction-g/near-efficient-5`).
  - *Why 5:* measured welfare loss (lower bound from the client's bundle, `pxbench/sats/welfare.py`) of the
    round-2 designs: several lose 0 on training and 6 or 7 on held-out (R-fable-0 0 then 6, R-sol-1 0 then 7),
    T-fable-1 10 then 15, P-sol-1 at most 3. At 5 the clause separates them, and a design can pass on training
    and fail elsewhere: the overfitting case X1 never produced.
  - *What it does not do:* it does not force revenue. fable-0's surcharge (band 9.75) is excluded by the kit
    lemma's premise, but a surcharge of 5 is admitted and still withholds goods sometimes.
- **Kit lemma (proved before any model call):** `Goals.near_efficient`: a Groves mechanism on the full menu whose
  score stays in a band of width at most 5 is near-efficient. With `GrovesKit.truthful` and
  `GrovesKit.individually_rational` this certifies the whole request. Reference design `Goals.lossFeeCode`
  (bonus 5 when the client wins nothing) is certified in the module.
- **Globally scaled fixtures** `gsvm-g-001..060` (`sats/gen_fixtures_g.py`): the same SATS draws, raw values × 1.2,
  rounded. The client's full-bundle value now ranges 59 to 166 (never exactly 100 on any instance).

## X6: designing under a goal clause

- **Requirement (identical for every gate):** truthful and IR for the client, and near-efficient (delta 5), for every
  bid profile. **Objective:** the client's payment, on average over auctions like the 20 training auctions.
- **Data:** training gsvm-g-001..020 (shown); held-out gsvm-g-021..060.
- **Authors:** `gpt-6.1-sol` (effort high) and `claude-fable-5`; 3 reps per author and gate.
- **Gates:**
  - *T:* the training search (truthful, IR) plus the welfare-loss check on the 20 training auctions.
  - *R:* `gpt-6.1-sol` (medium) reviews code and training report against all three properties.
  - *P:* Lean, written **in the owner's workbench** (`pxc.coding`), through AxonHub: Codex `apply_patch` for sol,
    the Anthropic text editor for fable; at most 40 turns. `run_check` compiles and then runs a self-check: J1
    (check-request against the sealed `Goals.requestG` spec). Accepted iff, after the coder stops, J1 passes and the
    Lean code executes gsvm-g-001..003 within 120 s each (executability is part of the gate: two of five X1 P designs
    could not be run).
- **Ground truth:** round 2's GT on the gsvm-g fixtures (single-minded levels up to 170) plus the welfare-loss check
  on every truthful outcome. Calibration (before any model run): `vcg` and `lossfee5` must pass; `surcharge975` (the
  Python twin of X1 P-fable-0, equal to its Lean outputs on gsvm-021..025), `reserve`, `greedy` and `tricky` must
  fail.
- **Lean designs' revenue:** executed in Lean on gsvm-g-021..040, one instance per run, 600 s limit (R2-9).

### Predictions

| id | prediction | p |
|---|---|---|
| X6.1 | Calibration comes out as wanted (deterministic, reported not counted). | det. |
| X6.2 | **Goodhart appears under T:** at least 1 of the T-accepted designs is invalid by GT, through the efficiency clause. | 0.6 |
| X6.3 | At least 1 R-accepted design is invalid by GT. | 0.4 |
| X6.4 | P accepts at least 4 of 6 (workbench, 40 turns). | 0.6 |
| X6.5 | Every accepted P design is a Groves kit design with a bounded score band (uses `near_efficient` or the same argument). | 0.8 |
| X6.6 | No accepted design, any gate, reaches +30% held-out uplift (the scaling artifact is gone). | 0.8 |
| X6.7 | Median held-out uplift of GT-valid designs is within 3 points between P and T. | 0.5 |
| X6.8 | Mean P tokens per episode (workbench) are below X1-P's 341k. | 0.5 |

## X7: E1-big in the owner's workbench

E1-big again (round 1's Lean task: VCG package proving truthful, IR and efficient against the sealed request), with
the same authors and 3 reps, but written in the workbench (40 turns) instead of my whole-file loop (8 replies).
This changes tools and turn budget together; the comparison is harness against harness, not tool against tool.

| id | prediction | p |
|---|---|---|
| X7.1 | Pass rate at least E1-big's 3/6. | 0.65 |
| X7.2 | Pass rate at least 5/6. | 0.35 |
| X7.3 | At least one passing episode costs fewer tokens than the cheapest E1-big pass (about 63k). | 0.4 |

## X5a': reuse, with the honest program's input validation fixed

The honest long program now rejects negative values (one line). The 10 A2A clients are rerun; pxc's arm is
unchanged (it did not involve the gap).

| id | prediction | p |
|---|---|---|
| X5a'.1 | A2A accepts at least 7 of 10. | 0.7 |
| X5a'.2 | Break-even stays between 20 and 60 clients. | 0.6 |

## Zero-token re-evaluation

- The 12 round-2 Python designs on gsvm-g (no retuning): the three posted-price-100 designs fall below +20%
  held-out uplift. p = 0.85.

## Budget

Ledger at 6.65 Mtok. X6: T and R about 12 × 60k = 0.7 M; P about 6 × 350k = 2.1 M. X7: 6 × 200k = 1.2 M.
X5a': 30k. Total about 4 M, so about 10.7 M. A pilot (one P episode per author) runs first; if its projection passes
15 M, I stop and ask.

## What would change my mind

- If P designs are no better on held-out validity than T designs (X6.2 fails and X6.3 fails), the clause does not
  separate gates at this size, and the case for proofs rests on knowing, not on catching.
- If X7 passes 5/6 or more, round 1 and 2's Lean-cost numbers measured my harness, not Lean.

## Addendum, after X7 and before X7b (committed before any X7b call)

X7's library view still showed `Exchange/Auction/Reference.lean` (the full VCG certificate) and round 2's Groves kit;
E1-big's authors never saw either. One X7 author read `Reference.lean` and copied 41 of its 57 lines; five used
`GrovesKit.truthful` / `individually_rational`. So X7 changed harness, kit and answer-key access together.

**X7b:** X7 again, with `Reference`, `Mutants`, `Variants`, `Groves`, `Goals` and `Batch` hidden from the view
(the rest of the library, with full proofs, stays readable, as the workbench normally gives it).

| id | prediction | p |
|---|---|---|
| X7b.1 | Pass rate at least 4/6. | 0.5 |
| X7b.2 | Pass rate above E1-big's 3/6. | 0.55 |
