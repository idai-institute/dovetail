# Sybil-resistance autoresearch

**Status: experiment.** Lean-checked within the bounds stated below. It is
excluded from production proof counts (AGENTS.md). The specification it targets
(`Dovetail/Properties/Sybil.lean`) and the interpreter and soundness proofs
(`Dovetail/Mechanisms/SybilMoulin.lean`) are production modules. The generated
certificates in `certificates/` are not.

## Loop

```
 propose ──► falsify (domain.py, exact, integer) ──► score ──► keep/discard ──► results.tsv
    ▲             │ counterexample                                  │ best.json
    └──── CEGIS cache of attacks replayed first ◄───────────────────┘
                                                                     ▼
                                       certify.py ──► Lean kernel (resource-limited)
```

Proposals come from two sources:

* `search.py table`: counterexample-guided hill climbing with restarts over
  share tables. Every attack found is cached and replayed against later
  candidates first.
* An LLM agent following `program.md`, which writes `candidates/*.py`
  (tables or free-form mechanisms) and runs `search.py module`.

`search.py exhaustive` enumerates all 13^5 tables. It is ground truth for
checking that the proposers find the optimum.

## Domain

One excludable good costs C = 12. Each identity bids an integer in 0..12. A
share table `t` charges `t[s-1]` per served identity when `s` are served. The
mechanism drops low bidders until stable. A principal with value v who
registers k identities gets `v·[any served] − Σ payments − c·(k−1)`. The first
identity is free and each extra identity costs `c` (stake, proof-of-personhood
effort, registration fee).

## Results

Each row is a share table found by the loop. The *exhaustive* column says
whether enumerating every table confirms that it is the efficiency optimum.

**Unilateral Sybil resistance.** One principal, any number of identities and
any misreport.

| extra-identity cost c | winning table | efficiency | exhaustive | Lean certificate |
|---|---|---|---|---|
| 0 | `[12, 6, 6, 6, ·]` (full cost alone, half each otherwise) | 0.8075 | optimum | `T12_6_6_6_6_c0`: ≤ 3 aliases |
| 2 | `[12, 6, 5, 5, ·]` | 0.8427 | optimum | not attempted (would need K = 7) |
| 4 | `[12, 6, 4, 4, ·]` | 0.8785 | optimum | not completed (K = 4 run is slow; stopped) |
| 6 | `[12, 6, 4, 3, ·]` (equal split for n ≤ 4) | 0.8872 | optimum | `T12_6_4_3_3_c6`: **every alias count** |

`·` marks the 5-identity entry. The objective does not reach it (n ≤ 4), but the
attack checks do. At c = 0 the loop rediscovers the known optimum of
Mazorra (2024, Prop. 3.3), which `Dovetail.Mechanisms.FragmentFunding` already
proves for unbounded aliases and rational bids. That validates the loop; it is
not a new result. As identities get more expensive, the optimal Sybil-proof rule
moves toward equal splitting. At c = 6 equal splitting is itself Sybil-proof, and
because 3 extra identities cost 18 > 12, Lean proves it for every alias count
via `Dovetail.Sybil.falseNameProofOn_of_within`.

**Pair coalitions.** Strong-Pareto resistance is checked in Python only. The
c = 4 and c = 6 winners above fail it. At c = 6, take values (4, 12) against
one other bid of 3. The two principals register 1 and 2 identities, all
bidding 3, and everyone is served at share 3. Utilities move from (0, 0) to
(1, 0). With the coalition constraint on, the loop finds:

| c | best coalition-resistant table | efficiency |
|---|---|---|
| 0 | `[12, 6, 6, 6, ·]` | 0.8075 |
| 2 | `[12, 6, 5, 5, ·]` | 0.8427 |
| 4 | `[12, 6, 5, 5, ·]` | 0.8427 |
| 6 | `[12, 6, 4, 4, ·]` | 0.8785 |

Exhaustive enumeration over all 13^5 tables confirms the c = 4 and c = 6 rows
as the optimum (2800 and 3780 tables pass, respectively). The c = 0 and c = 2
rows match the unilateral optimum, which is an upper bound, so they are optimal
too.

## Bounds on every Lean claim

* Values and bids are integers in 0..12. Bids above 12 are excluded as an escrow cap.
* The other identities are **arbitrary** (a dominant-strategy claim), but there are at most 2 of them.
* At most K aliases, unless the all-aliases theorem is present.
* Unilateral resistance only. Coalition resistance (`--coalition`) is checked in Python only.

## Commands

```sh
python3 search.py table --iters 1500 --sweep-costs 0 2 4 6
python3 search.py exhaustive --extra-cost 0
python3 certify.py --from-best 0     # runs Lean via scripts/resource_limited_run.py
```

Python needs no packages beyond the standard library.

`search.py module` accepts either `TABLE = [...]` or a callable `mechanism`.
Unilateral winners are saved in `best.json`; runs with `--coalition` save to
`best-coalition.json`, so the two feasible sets cannot overwrite each other.
Equal efficiency is resolved by lower surplus. `certify.py --from-best` reads
the unilateral file and certifies only its stated unilateral bounds.

Run `python3 tests/test_sybil_search.py` from the repository root for loader,
winner-isolation and objective regressions. These tests make no proof claim.
