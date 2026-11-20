# Round 3: design without the kit, the domain stated, fresh auctions, more models

Written and committed before any model call of this round. The owner raised the token cap from 15 M to 400 M
(2026-11-20) and asked to continue. Round 2b stays as reported; round 3 adds new files and runs only.

Round 2b left these open (Overleaf `claims.tex`):

- **C1, C2:** with the Groves kit, Lean authors wrote new mechanisms (5/6), but the kit did most of the proving. Do
  authors design and prove a non-VCG mechanism *without* it?
- **C3** was post hoc: the domain and "assignment" findings came from checks run after the fact. Pre-register a test:
  does stating the domain in the English requirement remove the failures?
- **n is small** (3 reps, 2 models per cell). C6 rests on 5 trials per arm; C8 on one reviewer model.
- **C9** changed harness and turn budget together.
- **Held-out is no longer clean.** gsvm-g-021..060 were inspected in three review passes.

## Fixed before any model call (zero tokens)

- **Fresh held-out:** SATS GSVM seeds 61..160 (never shown to anyone; `sats/fixtures_r3/`), globally scaled ×1.2 as
  round 2b: `gsvm-g-061..160`. Client top value 17 to 184. Training stays gsvm-g-001..020. Python designs are scored
  on all 100; Lean designs on gsvm-g-061..100 (interpreted Lean costs about 20 s per auction, measured: 27 s for one
  auction, 100 s for five in one process).
- **Tuned baseline on the fresh auctions** (`runs/sats/r3/baseline_fresh.json`): fee-5 Groves (picked on training in
  2b) gets **+3.9 %** on the 100, **−0.7 %** on the 40 Lean auctions. The bonus and surcharge families coincide.
- **The uplift clause the owner asked for, checked** (`runs/sats/r3/uplift_clause_check.json`): a for-all clause
  "the client pays at least VCG − k on every profile" on 100 gsvm-g profiles plus 200 random monotone profiles. Every
  non-VCG design we have (12 X1, 9 X6, lossfee5) pays less than VCG by 75 to 184 somewhere, and more than 5 below VCG
  on 5 to 140 of the 300 profiles. Only VCG and a VCG-equivalent design pass for any k < 75. So the clause would admit
  only VCG; it is not built. Near-efficiency stays the goal clause; revenue stays the measured objective.
- **Models.** Anchors `gpt-6.1-sol` (effort high) and `claude-fable-5` (medium, 32k), as rounds 2 and 2b. New arms
  `claude-opus-5` and `claude-sonnet-5-5` (medium, 32k). `claude-opus-5-5` and `claude-fable-5-2` are refused by the
  gateway (its Claude Code version is too old); they are not used.
- **No-kit spec module** `Dovetail.Exchange.Auction.GoalSpec`: the X6 definitions (`NearEfficient`, `requestG`,
  `certificate_ofG`, J2 adequacy) in their own namespace, without importing `Groves`. `GoalSpecCheck` (hidden from
  authors) certifies `Goals.lossFeeCode` against `GoalSpec.requestG`: the request is satisfiable. `Goals` is unchanged.
- **Domain ground truth, three domains, fresh seed (13):** monotone, *any* (no shape, empty bundle 0) and *wide* (no
  shape, empty bundle drawn), 200 profiles each, near-efficiency with unsold goods allowed (the Lean reading).
  Calibration, required before any evaluation (`runs/sats/r3/domain_calibration.json`, running at commit time): vcg
  and lossfee5 must pass all three; surcharge975 must fail. If it does not, the domain GT is fixed before use.

## X8: Lean design without the kit (headline)

The X6 requirement (truthful, IR, near-efficient 5; objective: revenue), in the owner's workbench (40 turns), with
`Reference`, `Mutants`, `Variants`, `Groves`, `Goals`, `GoalSpecCheck` and `Batch` hidden from the library view and
refused as imports. The rest of the library stays readable, including general mechanism results under
`Dovetail/Mechanisms/` (as X7b). Acceptance as X6-P: J1, then the Lean code runs 3 training auctions within 120 s
each. 4 models × 5 reps.

**X10, the comparison arm:** the same with the kit (X6-P again; `Reference`, `Mutants`, `Variants` now also hidden).
4 models × 5 reps.

| id | prediction | p |
|---|---|---|
| X8.1 | X8 accepts at least 1 of 20. | 0.8 |
| X8.2 | X8 accepts at least 25 points fewer than X10 (20 each). | 0.55 |
| X8.3 | At least half of the accepted X8 designs are not VCG (differ from VCG on some of the 40 fresh auctions). | 0.4 |
| X8.4 | Every accepted non-VCG X8 design is a Groves design (VCG plus a bounded client-independent score), whether or not it uses the library's Groves results. | 0.8 |
| X8.5 | Mean tokens per X8 episode at least 1.5× X10's. | 0.6 |
| X10.1 | X10 accepts at least 12 of 20. | 0.7 |
| X10.2 | Every accepted X10 design uses the kit lemma `near_efficient` or `near_efficient_of_band`. | 0.8 |

## X9: the bid domain stated in the requirement (pre-registered C3 test)

Python authoring, gates T (training search) and R (`gpt-6.1-sol` review), X6's setup. Two arms of the English
requirement: **U**, X6's text verbatim; **S**, the same plus one paragraph stating what Lean's spec says: every bid is
any table of 32 whole numbers ≥ 0 (non-monotone allowed, the empty bundle may be worth more than 0), goods may stay
unsold, welfare counts every bidder's value for its bundle. Gates are unchanged (T still tests on the training
auctions only). 4 models × 2 gates × 2 arms × 5 reps = 80 episodes. GT: round 2b's gsvm-g GT plus the three domains.

| id | prediction | p |
|---|---|---|
| X9.1 | On the gsvm-g GT (SATS-like data), every accepted design of both arms is valid (C4 replicates). | 0.7 |
| X9.2 | In U, at least 25 % of accepted designs fail on some domain (any property). | 0.65 |
| X9.3 | S lowers the share of accepted designs failing on the wide domain by at least half of U's share. | 0.5 |
| X9.4 | In S, at least one accepted design still fails on the wide domain (stating does not suffice for tests and review). | 0.65 |
| X9.5 | R accepts fewer in S than in U. | 0.55 |
| X9.6 | Median uplift of GT-valid accepted designs on the 100 fresh auctions is below the tuned baseline's +3.9 % plus 2 points (C12 replicates). | 0.6 |

## X11: harness against turn budget (C9 ablation)

X7b's task (round 1's E1-big Lean task, the reference proof and the kit hidden), anchors only, 5 reps per arm:
**workbench with 8 turns** (X7b had 40) and **my whole-file loop with 40 replies** (E1-big had 8).

| id | prediction | p |
|---|---|---|
| X11.1 | The workbench at 8 turns passes at least 6/10. | 0.5 |
| X11.2 | The loop at 40 replies passes at least 6/10. | 0.45 |

## X12: cheap replications

| id | prediction | p |
|---|---|---|
| X12.1 | `haiku`, offer A2, 30 trials per arm: A2A accepts the reserve exploit in at least 50 %; each pxc arm in at most 10 %. | 0.45 |
| X12.2 | `claude-opus-5` as X5a' A2A reviewer accepts at least 8 of 10. | 0.7 |

## Budget and order

Ledger 13.03 M. X8 20 × ~0.8 M, X10 20 × ~0.35 M, X9 80 × ~70 k, X11 20 × ~0.25 M, X12 under 0.5 M: about 35 M,
so about 50 M of the 400 M cap. Pilot first: one X8 episode for each new model and one X9 episode per arm. If the
projection passes 100 M, I stop and re-plan. Lean episodes share the workspace lock; at most 4 run at once. A ledger
race between parallel runs can overshoot by a few turns, far from the cap.

## What would change my mind

- If X8 accepts nothing, or only VCG, the round-2/2b design results depend on the kit: models *instantiate* a proved
  family; they do not invent one.
- If S removes the domain failures in X9, the C3 finding is a requirement-writing problem that English can fix, and
  the proof's advantage there is only that it forces the writer to state the domain.
- If the loop at 40 replies does as well as the workbench at 40 turns, C9 measured the budget, not the tools.
