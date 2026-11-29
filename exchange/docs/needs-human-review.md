# Lean statements that still need a human read

Lean checks that a proof matches its statement. It does not check that the statement says what we
mean. Everything listed here was written by an AI agent, compiles with standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`) and has **not** been read by a human. Until someone
reads the definitions below and ticks them off, treat the theorems that use them as unreviewed.

Only definitions and theorem statements need reading; proofs do not.

## `lean/Dovetail/Exchange/DataAccess/Differential.lean` (differential privacy, 12 Nov 2026)

- [ ] `LearnsPrivately ε δ adjacent svc`: is "every client program's result-and-transcript law is
  `(ε, δ)`-DP" the property we want? It reuses `Properties.DifferentialPrivacy` and `view`.
- [ ] `budgeted budget cost code`: the budget is the initial service state, a query is answered iff
  `cost q ≤ left`, and a refusal is the empty reply `[]`. Check that a refusal cannot be confused
  with a real answer in a way that matters, and that the budget never depends on the data.
- [ ] `learnsPrivately_budgeted`: the hypothesis is per-query pure DP (`δ = 0`); the conclusion is
  `budget`-DP for one dataset version. It says nothing about a sequence of dataset versions.
- [ ] `geometricNoise ε` and `noisy ε c`: noise is the difference of two geometric draws with ratio
  `exp (-ε)`. Check this is the intended discrete Laplace distribution.
- [ ] `noisy_private`: sensitivity is stated as `(stat x - stat y).natAbs ≤ Δ`.
- [ ] `Neighbours`: one row added or removed (not "one row replaced"). Replacement is two steps and
  costs `2ε`.
- [ ] `noisyCount ε keep` and `countReply`: the client chooses the predicate through its query;
  the reply is `[[("count", toString n)]]`.
- [ ] `not_learnsPrivately_of_reply`: claims exact deterministic answers have no finite `ε`.

Known gaps, not errors: `RandCode` is a law, not an executable. The executor runs deterministic
`Code` and draws no noise, and no gateway check uses `LearnsPrivately`. The guarantee assumes an
executor that samples exactly this law, freshly per call, and reveals only the reply.

## `lean/Dovetail/Exchange/DataAccess/Policy.lean` (release ceiling, 11 Nov 2026)

- [ ] `Within f g` and `RespectsCeiling g code := OnlyLearns g (service code)`: this is the
  statement the provider's gateway enforces before `propose`.
- [ ] `within_of_delivers`: "a request above the ceiling can never be served".
- [ ] `RespectsCeiling.seq`, `RespectsCeiling.normalized`.

## `lean/Dovetail/Exchange/DataAccess/Policies/GroupMean.lean` (11 Nov 2026)

- [ ] `groupMeans k deptField salaryField`: the owner's ceiling used in the benchmark. Check the
  threshold, which rows count as usable, the half-up rounding to 1,000 and the output format.
- [ ] `groupMeans_benchmark` (proved by `decide` on the 18-row dataset): check the expected value.
- [ ] `allRows_not_within`, `smallerGroups_not_within`: the witnesses.
