# The five approved extensions

The original `Arena`, strategy, temporal, game-theory and history-property APIs are
retained. These additions make previously implicit modeling choices explicit. They also
supply proof rules and examples; defining an interface is distinguished from realizing
it with a particular network stack, cryptographic library or device.

## 1. Interactive primitives and contextual refinement

`Primitives/Interface.lean` defines a stateful primitive with separate legitimate-call
and adversarial-interference operations. Each operation returns a normalized law over
new state, replies, declared leakage and charged work. A contract separates admissibility
from its guarantee. `Realizes` requires an actual admissible execution to exist as well
as the guarantee for every admissible run; an empty run set cannot establish realization.

`Primitives/Emulation.lean` formalizes a distinguishing experiment and its simulation
contract. Its essential quantifier order is:

> Choose one simulator mapping real attacks to ideal attacks, then compare acceptance
> probabilities for every security parameter, admissible attack and admissible context.

A simulator cannot be selected separately after seeing the context. `Emulation.comp`
composes simulators and adds their distinguishing errors. `Emulation.wrap` transports
the contract through a context transformation only when its admissibility closure is
proved. A primitive's error and the allowed contexts are part of the theorem statement.

`Interactive.lean` gives a concrete execution model for these experiments: finite
bit-tape adversary code issues queries to a **stateful oracle**. The oracle's protected
state persists across calls but is not placed on the adversary's tape. This matters for
signing registries, replay caches and TEEs. `interactiveExperiment` instantiates the
emulation interface using this interpreter and a normalized initial protected-state law.

`Primitives/Hardware.lean` supplies executable ideal interfaces for authenticated
snapshot sealing and a stronger globally scoped atomic version store. Their proven
properties include preservation of snapshot authenticity, a concrete authentic rollback,
monotonic version advancement and rejection of a repeated version claim.

**What is proved:** simulation transitivity, admissible contextual wrapping, interpreter
resource invariants, nonvacuity of the contract interface, and the listed ideal-storage
properties. **What is not claimed:** a universal concurrent-composition theorem for an
unspecified execution semantics, or a realization proof for TLS, AES, SGX or SEV. A real
implementation still needs an explicit simulator, a reduction and assumptions about
leakage, crashes, session naming and allowed contexts.

## 2. Strong linearizability and progress-aware refinement

`Online.lean` separates observable operation histories from concrete execution prefixes.

- `StrongLinearization` provides a witness function over observed histories; it is useful
  when such a function exists.
- `ExecutionStrongLinearization` allows witness selection to depend on the **concrete
  execution prefix**, including internal linearization events. This avoids artificially
  excluding implementations whose CAS succeeds before their public response is emitted.
- Every witness must satisfy the existing completion, input/output legality and real-time
  order predicates. Every extension must preserve the chosen sequential prefix.
- `strongLinearization_of_events` proves the online part once for an event projection.
  Its remaining premises explicitly require operation matching and sequential legality.
- Both interfaces have checked implications to the original `Linearizable` definition.

Witnesses erase concrete invocation/return timestamps. A pending call may be linearized
before its eventual return timestamp is known; the sequential result still includes its
ID, client, input and output. `ObservedHistory.Valid` and `HistoryExtends` constrain
observed timestamps, preserve previous responses and prevent forgetting responses from
the current observed event position as well as earlier positions. Timestamps are unique
event positions; the underlying histories require invocation order and sequential clients.

`ClockedRefinement` supplies a monotone, non-skipping clock correspondence plus a
**future-coverage obligation**. Every future abstract time must be reached at a later
concrete time. This rules out hiding an infinite stall behind a single abstract step.
Safety, eventuality and request/response properties transfer along that clock.
`ProgressCases.twiceClock` instantiates a two-concrete-steps-per-abstract-step clock.

`fair_rank_termination` handles eventual rank decreases rather than demanding a decrease
at every step. `sampled_rank_bound` handles progress in blocks. These are proof rules;
a protocol must establish their scheduling premises. The ring example separately proves
a concrete 41-step bound for every periodic permutation schedule.

**Current status:** `Examples/CASLinearizability` now supplies the checked two-call
operation-history bridge. General concurrent object implementations still need their own
probability- and strategy-preservation proofs. Strong linearizability is not automatically a strategic-refinement
theorem: leakage, costs, scheduler power and feasible deviations also matter.

## 3. Measure-valued kernels alongside PMFs

`KernelArena.lean` adds `MeasureSemantics.Plant`, with a probability initial measure and
a measurable Markov transition kernel. Policies are kernels; closing a plant composes
its dynamics with the policy while retaining the current state. The finite run measure
is proved normalized at every horizon. State can contain the complete available history.

`localPolicy` composes a controller with a measurable observation function, and its
information theorem proves that equal observations produce the same action law. A joint
controller is an explicit semantic choice: using an omniscient joint controller does not
automatically represent independent local strategies or a legal coalition.

`discreteKernel` embeds PMF transitions. `discrete_comp` proves that measure/kernel
composition equals the original PMF bind. `finite_backend_agreement` lifts this to every
finite horizon. Thus the backends agree on discrete models rather than assigning two
unrelated meanings to the same transition.

`unitPrior` is Lebesgue measure restricted to [0,1]. It has total mass one and every
singleton has measure zero. This is a genuinely continuous prior, which a PMF over real
values cannot represent.

The existing countable-history infinite execution semantics is also completed:
`InfiniteBridge.lean` proves unconditional finite-prefix consistency, finite/infinite
time-marginal equality and `infiniteRun_marginal` directly for the original `Arena.run`.
`perpetual_failure_zero` turns geometric bounds on finite marginals into a measure-zero
perpetual-failure event. Leader election uses this theorem.

**Current extension:** `ContinuousBridge` constructs infinite laws on general measurable
states and proves exact agreement with finite kernel execution. `ContinuousBayesian`
derives regular conditional utilities from actual infinite executions, proves conditional
integrability almost everywhere, and defines corresponding IC/IR contracts. These are
mathematical kernels; applications supply measurable local controller implementations.
See [the pipeline guide](../reference/PROTOCOL_PIPELINE.md) for current interfaces and limits.

## 4. Resource/security parameters and computational adversaries

`Resources.lean` contains finite code for a bit-tape machine: write, left/right movement,
branch, oracle query and halt instructions, plus explicit query/reply tape access. Every instruction consumes work. A query
also charges serialized input and response lengths. The private work tape survives
queries unchanged; only the dedicated query tape is sent, and replies enter a separate
reply tape. `initialConfig` places input on the private tape, so programs must explicitly
copy information into their outgoing query. Query count never exceeds charged
work. The code is fixed across all security parameters.

`PolynomialBudget` witnesses a bound `c*(security+1)^degree`. `PolynomialTime` requires
successful termination, no machine fault and work within that polynomial, for all
allowed inputs, oracles and supported executions. Running an arbitrary program with a
fuel cutoff does **not** prove it is polynomial time: it must actually halt successfully
within the declared budget. `halt_polynomial` supplies a concrete inhabiting example.

`Computational.lean` instantiates distinguishing experiments with these machines.
`Interactive.lean` extends execution to hidden persistent oracle state and provides the
corresponding `InteractiveAdversary`, budget obligations and an inhabiting halted program.
`interactiveRun_cost` propagates cost monotonicity and the query bound through the actual
probabilistic execution semantics. A random-bit service may be an oracle port.

`SecurityBudget` records security parameter, steps, queries and sessions for finite-
security estimates. `boundedError` forms a query-count multiplier when a primitive's
reduction justifies that bound. The existing `Negligible` predicate remains available for
asymptotic claims.

**Boundary:** this is an explicit oracle-machine model and cost convention. It is not a
proof that any named cryptographic implementation is secure against standard PPT, nor a
compiler from arbitrary Lean functions to machine code. Oracle implementation work and
hardware leakage belong in their own contracts. The machine class uses worst-case
polynomial termination; it does not silently substitute expected-polynomial time.

## 5. Economic principals and explicit implementation requirements

`Ownership` separates an economic principal from the protocol identities it owns. The
identity universe may be infinite while the active set is finite. Coalitions control
the active identities whose owners belong to the coalition. `AdmissibleChange` allows
new coalition-owned identities while preserving outsiders' identities and ownership.
A retained coalition-owned identity cannot be transferred onto an outsider without consent.
Reward aggregation preserves the total reward by `Ownership.total_reward`.

`Implementation.Specification` includes a solution concept, an outcome map and an outcome
requirement. Its `Full` property requires both equilibrium existence and that **every**
equilibrium has a good outcome. `Weak` requires one good equilibrium. This avoids a
vacuous full-implementation claim when no equilibrium exists. `transport_full` requires
a representation of every concrete equilibrium plus a concrete existence proof.

Congestion routing instantiates the distinction: the good equilibrium exists but an
inefficient one invalidates full implementation at the desired welfare bound. Assurance
shows why changing from Nash to pure SPE can change the implementation conclusion. The
Sybil example proves that a principal can gain by creating an alias and identifies the
resulting bounded-game equilibrium.

`CoalitionRefinement` represents every concrete coalition deviation, including correlated
and pooled-information deviations when those are in the selected coalition model.
Per-principal epsilon-resistance transfers with error `epsilon + deviationError +
honestError`. `approximate_transferable` makes the coalition-size factor explicit when
summing those per-member error bounds.

**Boundary:** an ownership map is an economic modeling assumption, not an identity-
resolution oracle. Dynamic entry/exit, external bribes, griefing, risk preferences and
budget limits need to be put into state, utilities and feasible deviations. No theorem
inferentially recovers them from on-chain identities.

## Core proofs worth reusing

| Proof | What a new protocol must supply | What Dovetail establishes |
|---|---|---|
| `ExplicitMachine.safety_of_check` | Actual successors, safety predicate, finite closed-state certificate | Safety for every execution and time |
| `ExplicitMachine.arena_safe` | Same certificate | Safety under the original probabilistic arena semantics |
| `Temporal.fair_rank_termination` | Eventual completion or a strict future rank decrease | Eventual termination despite stuttering |
| `ClockedRefinement.response` | Observation/time correspondence and future coverage | Preservation of request/response liveness |
| `strongLinearization_of_events` | Prefix-closed executions, legal history projection, verified event witnesses | A globally prefix-consistent linearization function |
| `Sampling.law_apply`, `laws_equal` | Exact finite sampler fibre counts | Statements about normalized observable PMFs |
| `Sampling.event_bound` | Pointwise likelihood inequalities | Inequalities for every output event |
| `Probability.infiniteRun_marginal` | Countable arena histories | Agreement of finite and infinite execution semantics |
| `Probability.perpetual_failure_zero` | Geometric bound on actual finite failure marginals | Measure-zero perpetual failure |
| `Primitives.honest_quorum_intersection` | Universe, fault set and quorum cardinalities | An honest common signer |
| `Primitives.quorum_certificate_unique` | Intersection plus honest scoped vote uniqueness | Unique certified value |
| `FiniteUtility.error` | Bounded utility and finite distributions | Payoff error bounded by utility bound times L1 distance |
| `StrategicGame.nash_randomized_deviation` | Finite action set and pure Nash inequalities | No gain from randomized unilateral deviations |
| `CoalitionRefinement.transport` | Representation of every joint deviation; both utility errors | Approximate per-principal coalition resistance |
| `Implementation.transport_full` | Concrete existence and representation of every equilibrium | Full implementation under refinement |

The bounded-utility qualification is essential: negligible observational error can
coexist with a substantial utility difference when a rare event has sufficiently large
payoff. Likewise, honest-trace equivalence says nothing about new profitable deviations.

## What the stress tests say about automation

The useful architecture is a common semantic kernel with several certificate producers:
finite exploration, invariant search, ranking functions, Bellman inequalities, finite
game checking, algebraic privacy proofs and primitive-security reductions. The producer
may be untrusted; a small theorem turns its checked certificate into the desired claim.

This package implements several such checking paths and their semantic bridges. It does
not implement an end-to-end automated protocol synthesizer, a universal property solver,
a verified frontend compiler, a general equilibrium-existence decision procedure or a
reduction proving all of TLS/consensus/hardware secure at once.

## Primary references for the modeled boundaries

- [TLS 1.3, RFC 8446](https://www.rfc-editor.org/rfc/rfc8446.html): handshake, record and early-data mechanisms.
- [Service identity, RFC 9525](https://www.rfc-editor.org/rfc/rfc9525.html): authenticating the intended service name.
- [Dolev–Strong authenticated Byzantine agreement](https://epubs.siam.org/doi/10.1137/0212045): round-sensitive authenticated broadcast.
- [HotStuff](https://arxiv.org/abs/1803.05069): a substantially richer consensus protocol with views and locking obligations.
- [Strong linearizability](https://arxiv.org/abs/1103.4690): prefix-preserving witnesses for concurrent implementations.
- [Universally composable security](https://eprint.iacr.org/2000/067): context/simulator quantifier discipline.
- [Rollback and forking protection for TEEs](https://arxiv.org/abs/1701.00981): why sealing alone does not supply state continuity.
- [Pinned mathlib trajectory construction](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean): the infinite measure construction used by the project.

These references explain relevant protocol/security concepts. They are not substitutes
for missing Lean implementation-realization theorems.


## Semantic repair additions

`Controllers.lean` supplies arbitrary private memory for individual controllers and
pooled coalitions, explicit activation/idle behavior, actual finite execution laws and
execution-derived coalition payoffs. `StatefulByzantineCorrect` quantifies over
arbitrary-memory coalition code and all support-compatible infinite paths; the original
`ByzantineCorrect` retains its view-based strategy scope. `ActiveConfidentiality` compares the same attack
code and environment with fixed coalition inputs. Views must include retained transcripts
when transcript privacy is intended. Activation itself must model physical opportunities;
calling a controller on every hidden global tick can leak timing through memory.

`Coupling.lean` iterates a coupling of initial states and transitions. Both marginals
and relation preservation are explicit obligations. Its coalition theorem applies to
`runCoalition`. `path_law_of_prefixes` establishes infinite observation-law equality from
all finite prefixes, not merely matching one-time marginals. `ApproximatePrivacy` supplies
failure coupling, dependent-event union bounds and conditional failure bounds. `AdaptivePrivacy` supplies adaptive pure-DP composition and
transfer from statistical implementation error. `ApproximateComposition` now adds additive
epsilon/delta adaptive composition, finite transcript budgets and exact finite pairwise
excess characterization; optimal general approximate-DP composition
is not claimed.

`Bayesian.lean` replaces arbitrary interim utility tables with posterior expectations of
the game's payoff. `BayesianGame.Context` requires conditional summability and conditions
only on supported types. `bayesian_ic_ir` derives approximate interim IR from approximate
IC and an available outside-option deviation. The former table predicates remain under
the deliberately narrower names `InterimIncentiveInequality` and
`InterimParticipationInequality`. `OperationalContext` binds a prior, a nonempty environment
class, horizon, actual utility and outside options to an arena. Its `bayesianContext`
uses that declared prior and additionally requires conditional summability.

`ExpectedTime.lean` defines first-completion time as an extended tail sum, proves the
expectation identity, and derives an expected-time bound and measure-zero nontermination
from integrated drift. Deriving that integrated inequality from a particular protocol's
conditional drift is a remaining application obligation. `Enforcement.lean` proves
`G / p ≤ D` suffices when every deviation's gross gain is at most `G` and expected
collectible penalty is at least `p * D`, with `p > 0`. Its Bellman-to-equilibrium bridge
requires a policy representation and payoff bound for every game deviation.


## Protocol pipeline follow-up

The [pipeline guide](../reference/PROTOCOL_PIPELINE.md) documents typed service programs, runtime channel
permissions, open linking, disjoint-port composition, exact service refinement, call
metering, execution-derived program/controller games, and checked verification bundles.
The sealed-auction bundle proves active pre-release privacy and actual-run incentives
against arbitrary-memory attacks, and includes a collusion counterexample. The CAS
example now has an operation-history linearizability proof for its two pre-invoked calls.
`Sequential` supplies finite public-time information-set assessments, actual Bayes
posteriors and fully mixed consistency; perfect-recall embedding is an application obligation.


## Completed auction pipeline additions

The [auction guide](../guides/AUCTION_PIPELINE.md) documents resumable participant programs,
controller/game/deviation correspondence, concrete history realization, symbolic
second-price proofs, full-lifetime disclosure simulation, a durable reference service,
timed crash/recovery and cost analysis, and proof-connected deployment contracts.
The default manifest checks 34 requirements. Existing exact privacy/incentive contracts
are preserved; deployment obligations and counterexamples remain explicit.


The newer [theory extensions](THEORY_EXTENSIONS.md) add a concurrent DSL, generalized
Groves and quorum results and potential-based dynamics. [Assumption packages](../reference/ASSUMPTIONS.md)
make declared conditional premises policy-checkable while preserving their precise scope.
