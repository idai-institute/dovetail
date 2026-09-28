# Multi-unit auctions: an unresolved research target

**Status (21 September 2026): the requested open problem has not been solved.**
Neither `BetterThanHalfExists` nor its negation has been proved. The repository
contains a precise query-model specification, a two-bidder baseline, a known
restricted impossibility result, and a counterexample to a proposed reduction.
These are verified partial results, not a new solution or a claim of novelty.
There is no protocol manifest claiming that the open problem is resolved.

## Provenance

The [EC 2026 workshop's open-problem collection](https://github.com/aieconcs/econcs-bench)
lists [this question with Noam Nisan as contributor](https://github.com/aieconcs/econcs-bench/blob/main/multi-unit-dsic/PROBLEM.md).
A [2013 research seminar by Shahar Dobzinski](https://econ.biu.ac.il/node/2671)
already described the deterministic approximation gap as a major open problem.
The current statement was checked on 21 September 2026; no later general
resolution was found in the literature search. That search is not an exhaustive
proof of absence.

Two primary papers guide the attempt:

- Dobzinski and Nisan, [Mechanisms for Multi-Unit Auctions](https://arxiv.org/abs/1401.3834),
  Section 4: fixed-range welfare maximization has a one-half barrier under
  sublinear information access. The Lean development below uses a direct
  adaptive value-query argument for this known obstruction, rather than
  formalizing the paper's stronger communication-complexity lower bound.
- Dobzinski and Nisan, [Multi-Unit Auctions: Beyond Roberts](https://arxiv.org/abs/1004.1449),
  Sections 4–5: scalable truthful mechanisms face a stronger barrier. The paper
  identifies removing scalability from its characterization as the outstanding
  step. That characterization and its removal are not proved in this repository.

## Exact target and model

There are `n` bidders and `m` identical indivisible units. Each bidder has a
normalized monotone valuation `v_i : {0,...,m} → ℝ`, with `v_i(0)=0`.
Nonnegativity follows from normalization and monotonicity. No bound on values,
concavity, prior, or diminishing marginal values is imposed.

An outcome consists of quantities `q_i` satisfying `sum_i q_i ≤ m` and real
payments `p_i`. Utility is `v_i(q_i)-p_i`; the seller's receipts do not enter
welfare. Units may be left unallocated. DSIC quantifies over every bidder,
every true valuation, every alternative report, and arbitrary other reports.
Individual rationality and nonnegative payments are not extra assumptions of
the research target, though the baseline proves both.

The desired uniform constant is `α > 1/2`, with

\[
\sum_i v_i(q_i(v))\ \ge\ \alpha\sum_i v_i(a_i)
\quad\text{for every profile }v\text{ and every feasible allocation }a.
\]

The mechanism must ask at most `C * (n + log₂(m+1) + 1)^d` value queries, for
fixed natural `C,d` independent of `n,m` and the valuation profile. The harmless
offsets define the budget at zero sizes. The full target quantifies over all sizes.

The [Lean model](../../Dovetail/Mechanisms/MultiUnit/Model.lean) defines
`BetterThanHalfExists` with the quantifier order

```
∃ α > 1/2, ∃ C d, ∃ program : (n m : ℕ) → Program ... (queryBudget C d n m),
  ∀ n m, DSIC (induced (program n m)) ∧ Approximates ... α
```

Profiles are supplied only when interpreting the already chosen tree. Thus a
program cannot inspect the whole valuation function in a free side computation.
`Program.done` returns an output; `Program.ask (i,q) continuation` receives the
single real answer `v_i(q)`. A continuation may depend on all earlier answers.
The interpreter records repeated queries and payments are part of the output.
The index bounds every branch, including answers inconsistent with monotonicity.
A uniform bound on valid profiles can be enforced by truncation off that domain.

This is a mathematical decision-tree model of **query complexity**: exact real
answers and arbitrary mathematical branching are allowed. It does not claim
polynomial runtime, a finite uniform machine-code implementation, bounded
precision, or a deployed auction. The bit-machine resource model elsewhere in
Dovetail remains distinct. The [query interpreter](../../Dovetail/Query.lean)
proves its length bound and adaptive indistinguishability without a protocol axiom.

## Proved results

| Result | Lean declaration | Scope |
|---|---|---|
| Agreement on asked values preserves output and query path | `Query.Program.indistinguishable` | Arbitrary adaptive query programs |
| DSIC implies the two-report weak-monotonicity inequality | `DSIC.weak_monotonicity` | Arbitrary sizes and real valuations; does not itself verify payments |
| Every interior complete split is forced on a suitable threshold profile | `better_half_forces_split` | Two bidders; any allocation rule guaranteeing `α>1/2` |
| At least `m-2` queries on the linear valuation profile | `maximalInRange_query_bound` | Two bidders; exact welfare maximization over a fixed range; `α>1/2` |
| No uniform polynomial-in-log-size family with those properties | `no_polynomial_maximalInRange` | The same fixed-range restriction; fully quantified over sizes |
| Two queries, DSIC, individual rationality, nonnegative payments, half welfare | `bundled_queries`, `bundled_dsic`, `bundled_individually_rational`, `bundled_nonnegative_payments`, `bundled_half` | Two bidders; all valuations and item counts |
| That baseline cannot beat half | `bundled_not_better_half` | Explicit two-unit, unit-demand witness |
| Maximum-value normalization can destroy DSIC | `fixedThreshold_dsic`, `normalization_not_dsic` | Explicit one-unit counterexample to a general transformation |

The theorem files are [RangeBarrier](../../Dovetail/Mechanisms/MultiUnit/RangeBarrier.lean),
[AsymptoticBarrier](../../Dovetail/Mechanisms/MultiUnit/AsymptoticBarrier.lean),
[Bundled](../../Dovetail/Mechanisms/MultiUnit/Bundled.lean), and
[Normalization](../../Dovetail/Mechanisms/MultiUnit/Normalization.lean).

### Why the fixed-range proof works

Fix an interior split `(k,m-k)`. Give each bidder value one precisely when it
receives its entire respective demand. That split yields welfare two; every
other feasible allocation yields at most one. Any better-than-half rule must
therefore output exactly that split on this profile. Its report-independent
range must consequently contain every interior complete split.

Now answer all queries using the linear profile `v_0(q)=v_1(q)=q`. Suppose a
positive interior quantity `k` was neither asked of bidder zero nor allocated
to that bidder. Replace its valuation by `v'_0(q)=q+1[q=k]`. This remains
normalized and monotone, and every answer on the original adaptive path is
unchanged. The interpreter theorem forces the same output. Its welfare is at
most `m`, whereas the available split `(k,m-k)` has welfare `m+1`, contradicting
exact optimization over the range. At most one of the `m-1` interior quantities
can escape this argument, yielding the bound `queries ≥ m-2`.

The asymptotic theorem separately proves that every proposed fixed polynomial
in `log m` is smaller than this lower bound for some `m`; it does not infer an
asymptotic result from finitely many tests.

### Why the baseline stops at half

Ask each of two bidders for its value for all `m` units. Give all units to the
larger report, breaking ties toward bidder zero, and charge the other report.
Every feasible allocation has welfare at most the sum of those two full-bundle
values, so the winner supplies at least half. With two units and two bidders
who each value one unit at one, bundling obtains one while splitting obtains two.
This simple baseline's guarantee is expressly limited to two bidders.

## Attempts that do not close the gap

1. **Use Dovetail's existing public-menu optimizer.** Its range is independent
   of reports. The proved fixed-range theorem rules this route out for the
   target guarantee and query budget.
2. **Normalize valuations to get scalability for free.** Start with a DSIC
   one-unit rule in which bidder zero faces a fixed price of one-half and bidder
   one's report is ignored. Divide reports by their maximum, run the rule, and
   rescale its payments. At true values `(4,2)`, bidder zero pays two; reporting
   two instead retains the unit and reduces its payment to one. Lean verifies
   utilities two and three and the failure of DSIC. This refutes the proposed
   general normalization step; the example is not a lower bound for every
   mechanism satisfying a better-than-half welfare guarantee.
3. **Take a limit along valuation scales.** No general reduction was obtained.
   A pointwise limit would still need a proof of existence, preservation of
   truthfulness and approximation, and an implementation with the original
   query bound. None of those missing steps is assumed as an axiom here.

What remains is a mathematical research obstacle: construct and prove a
non-fixed-range, non-scalable truthful mechanism with the full guarantee, or
prove a general lower bound without those restrictions. Lean can express that
question; adding more DSL primitives does not supply the missing argument.
The production target is a definition, not an axiom or an unfinished theorem.

## Checking and trust boundary

All six new production modules are imported by `Dovetail.lean` and covered by
the module-origin dependency audit in `Audit.lean`. There are no added protocol
axioms, theorem placeholders, unverified solver claims, or restricted-domain
assumptions hidden in the full target. `MaximalInRange` is an explicit premise
of the restricted lower bound, not a consequence inferred from DSIC.
See [validation evidence](../../VALIDATION.md) for recorded commands and results.

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- lake env lean tests/MultiUnitRegressions.lean
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 Audit.lean
python3 scripts/resource_limited_run.py -- lake build dovetail-audit
python3 scripts/resource_limited_run.py -- python3 scripts/kernel_replay.py
```

The regressions reject an arbitrary purported small-query fixed-range program,
exercise a nonconcave legal valuation, distinguish the baseline from the strict
target, and check the normalization failure. These are theorem/counterexample
checks, not a finite search offered as a solution.
