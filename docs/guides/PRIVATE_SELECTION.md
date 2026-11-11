# Private empirical selection with an enforced query budget

A data custodian can select a useful classifier, pattern, or policy without publishing
the underlying records or exact scores. A requester supplies a public finite family of
Boolean tests, and the service favors candidates satisfying more records. For classifier
selection, the test is whether the candidate correctly labels a training record.

The mathematical mechanism is exponential selection, with an exact integer sampler and
an adaptive service protocol. This is a formalization of established differential-privacy
methods, not a claim of a new privacy algorithm. Background:
[Dwork and Roth, §3.4 and composition](https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf).

```sh
lake exe frontier-demo
python3 scripts/dovetail.py check protocols/private-selection.json --model-only --strict-assumptions
lake env lean tests/FrontierRegressions.lean
```

## Protocol and exact sampling

The database has public size `N`. A query supplies `k > 0` public candidates, each a
Boolean predicate on a complete record. Candidate `o` has score `s(o)`, the number of
records satisfying it. Replacing one record changes every score by at most one; this
sensitivity statement is proved for arbitrary record types and query families.

Publish positive integers `p >= q > 0`. Set `b = p/q` and assign integer weights

```
w(o) = p ^ s(o) * q ^ (N - s(o)).
```

Privately sample a uniform ticket from the multiset with `w(o)` tickets for candidate
`o`, and return that candidate. Lean proves that this exact finite sampler realizes
probabilities proportional to `exp(log(b) * s(o))`: the common factor `q^N` cancels.
Both integer counting and the equality with the normalized real distribution are
proved. No floating-point approximation is used in this reference sampler.

Integer bases are a special case. Rational bases permit small positive epsilon:
`17/16`, for example, has per-query epsilon `2 * log(17/16)`, approximately 0.121.
The exact theorem uses the logarithmic expression, not a rounded decimal constant.

A persistent service starts with `B` tokens. Each accepted query spends one token.
After exhaustion it returns `none`, without reading the database or sampling a result.
The public log records queries, responses and refusals. Queries can depend on all
previous answers, and the client can randomize, stop early, or continue after exhaustion.

## Proved guarantees

The privacy convention is **central, pure differential privacy** for replacement of
one complete record, with fixed public database size and candidate universe.

| Property | Exact scope / theorem |
|---|---|
| General exponential privacy | `differential_privacy`: arbitrary real scores with sensitivity `Δ`, nonnegative scale `λ`, epsilon `2λΔ`, delta 0, every output event |
| Normalization is included | `Weighted.ratio_bound` bounds both the selected weight and the data-dependent normalizer |
| Whole-record sensitivity | `sensitivity`: arbitrary Boolean candidate tests, not a fixed enumerated dataset |
| Exact integer implementation | `sampled_exact`, `integer_exponential`, `rational_exact` |
| Actual sampling DSL | `sampler_interpreter`: the internal finite-sampling program realizes the specified response PMF |
| Arbitrary adaptive clients | `PrivateService.run_privacy`, `client_privacy`: every terminating DSL interaction tree, including randomized client code |
| Complete public transcript | All queries, replies, refusals, remaining budget, and arbitrary client return value are protected together |
| Enforced budget | `accepted_calls_bounded`: every supported execution has at most `B` accepted calls; clients need not voluntarily stop |
| Total privacy cost | Epsilon `B * 2 * log(p/q)`, delta 0 |
| Accuracy | For any reference candidate and real gap `g`, probability of scoring at least `g` worse is at most `k * exp(-log(p/q) * g)` |
| Postprocessing | `view_privacy`: any data-independent function of the protected execution preserves the bound |
| Actual arena bridge | `actual_arena` identifies the representative arena's public output with the service execution law |

The generic privacy-service theorem is a new reusable foundation. It accepts any
per-query pure-DP response kernel, not only exponential selection. Its proof is by
structural induction over actual DSL programs. Adaptive calls compose through the
actual probabilistic bind, local client randomization consumes no extra privacy budget,
and the exhausted branch is data independent.

The theorem compares the **same client program** on neighboring databases. The client
can learn from service replies, but cannot receive additional private database access
outside that API. The service's private database parameter is not part of its public
state. The representative arena internally retains that database; its public-view
projection, rather than its entire internal state, is the privacy observation.

## Example and a checked privacy failure

Six labeled Boolean-feature records admit three classifiers: always false, always true,
and copy the feature. Their empirical scores are `[3, 3, 6]`. With `p=2, q=1`, the exact
ticket counts are `[8, 8, 64]`, so the perfect empirical classifier is returned with
probability `4/5`. The demo computes the exact ticket counts, not a Monte Carlo estimate.

Replacing one record changes counts to `[4, 16, 32]`. The output probabilities retain
the proved DP bound, but the **total number of tickets** changes from 80 to 52.
`ticket_total_leak` proves that releasing that total violates every finite pure-DP
bound for this neighboring pair. Thus a correct output distribution does not justify
exposing the sampler's allocation size, memory use or execution time.

The representative client chooses its second query based on the first answer and makes
three calls with only two tokens. The generic theorem includes its third refusal and
all public query information. It also covers every other terminating client tree.

## Typed deployment assumptions

```sh
python3 scripts/dovetail.py check protocols/private-selection.json \
  --strict-assumptions --claim privacy/deployed-adaptive-transcript \
  --allow-package exact-hidden-randomness \
  --allow-package persistent-private-query-service
```

The raw deployment subject supplies actual response kernels and an actual observed
law without bundled correctness evidence. The argument separately requires:

- `sampling/exact-private-randomness`: response kernels equal the verified exact laws.
- `execution/budgeted-complete-public-view`: the observed law is the persistent budgeted
  service execution, with no additional database or sampler side channel.

Either premise can be banned independently. Their joint consistency has a reference
implementation witness. These are explicit conformance predicates, not logical axioms
or evidence about an installed random generator, operating system, or hardware enclave.

## Limits

The score-tail bound concerns empirical usefulness, not population generalization,
fairness of the selected classifier, causal validity, or protection against malicious
training-data insertion. Add/remove adjacency and user-level groups need their own
sensitivity/budget treatment. No local-DP or cryptographic custody guarantee is claimed.

The exact ticket sampler is deliberately simple and can require exponentially many
tickets. It is not a constant-time or practical large-database sampler. The mathematical
law and deterministic ticket mapping are executable; the uniform private randomness
primitive still needs a deployment realization. An optimized sampler must establish
exact distribution equality, or transfer privacy through an explicit error bound.

The budget persists throughout a service execution, including linked or sequenced
client programs. Creating a fresh service execution resets the budget. Cross-session
accounting, persistent storage against rollback, and infinite client interaction need
further proofs. The theorem covers every finite terminating interaction tree; it does
not assert a single privacy guarantee over an unbounded stream of fresh budgets.

## Source map

- [Weighted.lean](../../Dovetail/Privacy/PrivateSelection/Weighted.lean) and [Exponential.lean](../../Dovetail/Privacy/PrivateSelection/Exponential.lean): general normalization, privacy and accuracy.
- [ExactSampler.lean](../../Dovetail/Privacy/PrivateSelection/ExactSampler.lean) and [Rational.lean](../../Dovetail/Privacy/PrivateSelection/Rational.lean): exact integer tickets and rational tuning.
- [Queries.lean](../../Dovetail/Privacy/PrivateSelection/Queries.lean): whole-record adjacency and sensitivity.
- [PrivateService.lean](../../Dovetail/Protocol/PrivateService.lean): generic adaptive-client privacy and enforced accounting.
- [Protocol.lean](../../Dovetail/Privacy/PrivateSelection/Protocol.lean), [Scenarios.lean](../../Dovetail/Privacy/PrivateSelection/Scenarios.lean): service instantiation, sampling DSL and failure witness.
- [Bundle](../../Dovetail/Examples/PrivateSelection.lean), [assumptions](../../Dovetail/Examples/PrivateSelectionAssumptions.lean): eleven requirements and typed policy integration.
