# Proportional public budgeting with checked settlement

This development starts with a published institutional requirement: allocate a
shared public budget without repeatedly excluding cohesive minority interests.
It supplies an executable allocation rule, a typed Dovetail settlement service,
and general Lean proofs. The initial implementation is committed at `dd56372`; the
[validation record](../../VALIDATION.md) records the complete checks. The
allocator now uses **Residual-Budget Greedy for approvals** and an optimized
**Greedy Cohesive Rule (GCR) for general scores**, followed by exhaustive
completion. This is a formal construction from an
external specification, not a new voting rule or a solution to an open conjecture.

The [requirements](PARTICIPATORY_BUDGETING_REQUIREMENTS.md) were committed as
`71962e4` before implementation. The source is Peters, Pierczynski and Skowron,
[*Proportional Participatory Budgeting with Additive Utilities*, NeurIPS 2021](https://papers.nips.cc/paper/2021/file/69f8ea31de0c00502b2ae571fbab1f95-Paper.pdf),
particularly Definitions 9–11 and Theorem 3. The researchers'
[Equal Shares site](https://equalshares.net/) explains the public-budgeting problem.
No municipality commissioned or reviewed this implementation.

## Inputs and exact requirement

There are `n > 0` voters and `m` projects. The accepted ballot profile is closed
before this protocol starts. The budget `B`, project costs `c(p)`, and reported
additive scores `v(i,p)` are nonnegative integers. Define

\[
 C(T)=\sum_{p\in T}c(p),\qquad u_i(T)=\sum_{p\in T}v(i,p).
\]

The returned set `W` satisfies all three conditions:

- **Feasible:** `C(W) ≤ B`.
- **Full Justified Representation (FJR):** for every nonempty voter group `S`,
  project bundle `T`, and integer `β ≥ 0`,
  \[
  nC(T)\le |S|B\quad\land\quad (\forall i\in S,\ u_i(T)\ge\beta)
  \quad\Longrightarrow\quad
  \exists i\in S,\ u_i(W)\ge\beta.
  \]
- **Exhaustive:** every omitted project is unaffordable to add:
  `p ∉ W → B < C(W ∪ {p})`.

FJR considers overlapping groups and bundles, not a predefined partition into
neighborhoods. It guarantees sufficient utility to **some member** of each
qualifying group; it does not promise every member the same utility or their
particular alternative bundle. It is neither the cooperative core nor strategic
coalition resistance. Scores are treated as reports; honest reporting is not
proved. The published real-score setting is broader than this integer domain.

For approval ballots `A_i`, take `v(i,p) = 1` when `p ∈ A_i` and zero otherwise.
Then `u_i(W) = |W ∩ A_i|`. The proved approval EJR specialization says that if a
nonempty group can proportionally afford `T` and unanimously approves `T`, some
member obtains at least `|T|` approved winners.

The definitions are ordinary Lean propositions in
[Model.lean](../../Dovetail/Institutions/ParticipatoryBudgeting/Model.lean):

```lean
def Cohesive (S : Voters n) (T : Projects m) (beta : ℕ) : Prop :=
  S.Nonempty ∧ n * E.expense T ≤ S.card * E.budget ∧
    ∀ i ∈ S, beta ≤ E.utility i T

def FJR (W : Projects m) : Prop :=
  ∀ S T beta, E.Cohesive S T beta → ∃ i ∈ S, beta ≤ E.utility i W
```

## Executable construction and proof

The default allocator detects approval ballots (all scores are zero or one).
These use the project-cost Residual-Budget Greedy rule from Nicholas Teh,
[*Strengthening Full Justified Representation: Efficient Verification and Computation*,
2026 preprint, Algorithm 3](https://arxiv.org/html/2608.11500v1#S6.SS2).
At levels `h = m, …, 1`, each voter below level `h` can contribute at most
`balance(i) / (h - u_i(W))` to a project they approve. Select the first affordable
project and collect its price in voter index order, respecting those caps.
Virtual balances start at `B` and project prices are `n*c(p)`; this scaling also
supports `B=0` and free projects without dividing by the treasury.

The direct Lean proof in
[ResidualFairness.lean](../../Dovetail/Institutions/ParticipatoryBudgeting/ResidualFairness.lean)
shows **the original exact FJR predicate**, rather than assuming the paper's
result. For a cohesive group still below level `β`, it maintains

\[
\sum_{i\in S}\frac{b_i\,u_i(T\setminus W)}{\beta-u_i(W)}
\;\ge\;n C(T\setminus W).
\]

Purchases at levels `h ≥ β` preserve this inequality. If the group were still
unrepresented when level `β` stopped, the inequality would imply an affordable
remaining project, a contradiction. The implementation proves the scan reaches
a genuine stopping condition. This development claims FJR; the paper's stronger
FJR+ and priceability results are not formalized here.

For general integer scores, each round enumerates project bundles `T` and utility
levels `β = u_i(T)` actually attained by voters. A candidate's voter group is
**all remaining voters** whose utility for `T` is at least `β`. Choose the first
affordable candidate with maximal `β`, add its projects, and remove its voters.
There is no voter-subset or numeric-threshold enumeration. The public tie order
is bundle order, then voter index; this can change outcomes compared with the
older rule without changing the requirements.

All rounds retain the original `n` and `B`. Finally, both paths visit projects
in public index order and add those that still fit the treasury.

The implementation contains no fairness assumption or optimization oracle.
`subsets_complete` covers every project bundle, and `candidate_cover` proves
that every eligible coalition is dominated by a generated supporter group; `select_maximal`
proves actual search maximality. The recursive `greedy_spec` establishes both
budget accounting and representation. Every round is charged to a disjoint
removed voter group. For any putatively underrepresented group, consider the
first chosen group that intersects it: maximality of the chosen threshold and
nonnegative utilities give the required represented voter. If there is no
intersection, the group remains for the recursive proof. Completion adds
projects and therefore preserves FJR.

The main theorem in
[Allocation.lean](../../Dovetail/Institutions/ParticipatoryBudgeting/Allocation.lean)
is:

```lean
theorem allocation_meets (population : 0 < n) : E.Meets E.allocate
```

It quantifies over arbitrary finite voter and project counts and arbitrary
nonnegative integer costs and scores, not just the demo elections.

The approval path has no exponential subset search: at most `m` projects are
purchased across `m` levels, using exact rational arithmetic. General scores still
require exponential project-bundle search, with at most `n*2^m` proposals per
round and at most `n` rounds; score magnitudes affect arithmetic sizes, not the
number of thresholds enumerated. Exact general-score FJR already requires solving
knapsack when there is only one voter. Polynomial-time approval allocation does
not imply polynomial-time verification of arbitrary proposed FJR outcomes.

## DSL service, state and guarantees

[Protocol.lean](../../Dovetail/Institutions/ParticipatoryBudgeting/Protocol.lean)
exposes a dependent reply interface:

| Call | Reply | State effect |
| --- | --- | --- |
| `finalize` | Selected project set | Compute and durably store the outcome once |
| `pay p` | Success bit | Transfer the fixed project cost if selected and unpaid |
| `status` | Outcome and treasury balance | Read state |
| `restart` | Unit | Preserve durable state |

State contains the optional outcome, the paid-project set, treasury cash and
**separate project credit balances**. A successful payment inserts the project
in the ledger, subtracts its cost from cash, and adds that cost to its account.
An unselected or already-paid request changes nothing. A zero-cost payment is
still recorded, so it is also accepted at most once.

For every adaptive randomized terminating `Program (api m) X`, every supported
execution outcome satisfies the invariant. Consequently:

- Finalized outcomes meet feasibility, FJR and exhaustiveness.
- Only selected projects receive payments, and project credits are exactly their
  cost if paid and zero otherwise.
- Treasury cash plus the sum of project credits always equals `B`.
- Finalized outcomes cannot change through later calls.
- The paid ledger is monotone. Retries fail even after arbitrary intervening
  clients, including restart and further finalization calls.

[Progress.lean](../../Dovetail/Institutions/ParticipatoryBudgeting/Progress.lean)
provides this actual DSL script:

```lean
Program.requests (.finalize :: (List.finRange m).map Request.pay)
```

Its distribution is proved exactly equal to a single final state in which every
selected project is paid. Its metered execution makes **exactly `m+1` calls**.
This is a service-call count: finalization contains the expensive allocation
search. No progress claim is made for a client that never calls the service.

The new generic [Program invariant rules](../../Dovetail/Protocol/Invariant.lean)
lift per-call invariants to all DSL clients, and connect typed request lists to
deterministic execution and exact call meters. They are reusable independently
of budgeting. The certificate's arena also invokes this same concrete handler;
its all-strategy safety requirement is tied to actual arena executions. Its
default profile issues status calls; progress is proved for the separately defined
honest DSL script above, rather than inferred from the arena's default profile.

## Examples that separate the claims

**Majority capture.** Three voters share budget 3 and four unit-cost projects.
Two approve projects `{0,1,2}`; the third approves `{3}`. Selecting `{0,1,2}`
maximizes total approvals but violates FJR: the third voter can afford project 3
with its one-third share. Lean proves this failure and derives that the verified
allocation must include project 3 from the general FJR theorem.

**Manipulation boundary.** With two voters, three unit-cost projects and budget 2,
the first voter approves nothing and the second truly approves `{0,2}`. The fixed
tie order returns `{0,1}`. If the second voter instead reports only `{2}`, the
rule returns `{0,2}` and their true utility increases from 1 to 2. Both allocations
meet FJR for their submitted profiles. The exact witness is kernel-checked; this
protocol is **not strategyproof**.

**Free projects.** A zero-budget election with zero-cost projects includes them
all. Empty project sets are also supported. Neither requires a positivity
assumption on individual costs.

See [Scenarios.lean](../../Dovetail/Institutions/ParticipatoryBudgeting/Scenarios.lean).

## Reproduction and evidence

```sh
python3 scripts/resource_limited_run.py -- lake build participatory-budgeting-demo
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/participatory-budgeting.json
python3 scripts/resource_limited_run.py -- python3 tests/test_participatory_budgeting.py
```

The compiled demo reads one JSON election per line, for example:

```json
{"budget":3,"costs":[1,1,1,1],"scores":[[1,1,1,0],[1,1,1,0],[0,0,0,1]]}
```

It returns the selected and paid projects, cash, credits, retry results and script
call count. The independent Python references use rational capped payments for approvals
and supporter groups for scores; exhaustive coalition search separately checks
score maximization and the FJR predicate. Tests compare the compiled
Lean results on all two-voter/three-project approval profiles at budgets 0–3,
120 seeded variable-cost approval elections, 120 general-score elections and edge cases. They separately check
every coalition/bundle pair for FJR, plus feasibility, exhaustiveness and actual
settlement accounting. These are supplemental finite checks; the universal
claims are symbolic kernel-checked proofs.

## Assumptions, limitations and external validation

The v3 assurance package separates initial-state conformance from atomic durable
step conformance for a supplied platform. Conditional arguments use those
explicit typed predicates, and a concrete reference jointly satisfies them.
Neither premise states FJR, conservation or replay safety as an axiom. The
mathematical reference certificate has no domain-premise dependencies.

This does not establish that a real bank, database or server implements the
handler. Atomic execution, durable balances and fixed project accounts are the
modeled substrate. There is no arbitrary storage corruption, rollback, distributed
consensus or network adapter. Project costs, voter registry and accepted scores
are fixed inputs. Eligibility checks, ballot collection and closing, privacy,
Sybil resistance, bribery resistance, sincere scores, external payments and
physical project delivery are outside the theorem.

For Dovetail's eventual generation loop, this is one concrete requirements-to-
protocol-to-certificate exercise with a criterion taken from outside the repo.
The agent supplied the design and proofs using published mathematics. It is not
an autonomous synthesis benchmark, evidence of algorithmic novelty, an
independently reviewed formalization or external institutional adoption. A useful
next external assessment would have budgeting researchers review the definition
correspondence and protocol designers review the settlement model, with a fixed
set of new requirement variants supplied independently of this implementation.
