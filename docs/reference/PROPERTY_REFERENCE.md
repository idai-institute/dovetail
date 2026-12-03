# Property reference

This is a mathematical reading guide to the implemented definitions. Let
$\rho:\mathbb N\to S$ be an execution trace, $R$ a declared set of executions,
$H$ the honest identities, and $U_i$ an explicitly defined utility. A definition
below is a specification; a protocol needs its own proof. The
[protocol catalog](PROTOCOL_CATALOG.md) lists what each certificate actually checks.

## Safety, progress and fairness

Definitions: [`Temporal`](../../Dovetail/Temporal.lean),
[`Properties.Trace`](../../Dovetail/Properties/Trace.lean).

| Property | Mathematical statement on a trace |
| --- | --- |
| State invariance | $\forall t,\ I(\rho(t))$ |
| Eventual reachability (`Liveness`) | $\exists t,\ Q(\rho(t))$ |
| Termination (`Termination`, same as `IrreversibleCompletion`) | $(\exists t,\ Q(\rho(t)))\wedge\forall t\le u,\ Q(\rho(t))\Rightarrow Q(\rho(u))$ |
| Quiescence, `Termination (Quiescent enabled)` | as above with $Q(s) := \forall a,\ \neg\mathit{enabled}(s,a)$: eventually nothing is enabled, and once nothing is, nothing ever is again |
| Response, `LeadsTo P Q` | $\forall t,\ P(\rho(t))\Rightarrow\exists u\ge t,\ Q(\rho(u))$ |
| Bounded response, `Within k P Q` | $\forall t,\ P(\rho(t))\Rightarrow\exists u\in[t,t+k],\ Q(\rho(u))$ |
| Eventual stability | $\exists t,\ \forall u\ge t,\ Q(\rho(u))$ |
| Infinitely often | $\forall t,\ \exists u\ge t,\ Q(\rho(u))$ |
| Weak fairness | Eventually always enabled $\Rightarrow$ infinitely often taken |
| Strong fairness | Infinitely often enabled $\Rightarrow$ infinitely often taken |

Availability and censorship resistance instantiate `LeadsTo` for each identified
request. A request identifier prevents an unrelated later request from witnessing
progress. Fairness needs a precise enabled/taken predicate or an asynchronous
event contract. `AvailabilityOn` and `CensorshipResistanceOn` additionally require
nonempty run families and a reachable trigger for every advertised request.
The per-trace predicates remain conditional: no request need occur on a quiet trace.
Fairness alone does not imply `Within k` for a fixed $k$.

General `Safety P` classifies **trace properties**: every trace violating $P$
has a finite prefix for which **every** infinite extension also violates $P$.
`SamePrefix` and `BadPrefix` make the prefix and extension quantifiers explicit.
`stateInvariant_safety` proves that every state invariant is safety. The converse
fails on a fixed state space: nondecreasing traces are a safety property that no
predicate of just the current number can express. This follows the finite-prefix
definition in [Alpern–Schneider, §2](https://www.cs.cornell.edu/fbs/publications/85-650.pdf).
The reachability rows above are particular temporal predicates, not a
classification of all liveness properties.

A contract is satisfied only if some execution in $R$ satisfies its assumptions, and
$\forall\rho\in R,\ \operatorname{assumptions}(\rho)\Rightarrow
\operatorname{guarantees}(\rho)$. For supported finite arena executions,
[`Model.HistorySafety good`](../../Dovetail/Protocol/Verification.lean) quantifies over
all types, all participant profiles, allowed environments, all horizons and every
history in the resulting run's support. `good θ h` can refer to the private inputs,
past states, actions and emitted events. It cannot recover an unmodeled channel.
`Model.StateInvariant I` is exactly its specialization to `I (History.current h)`.
`historySafety_of_invariant` connects type-indexed inductive invariants to history
safety; `stateInvariant_of_invariant` supplies the current-state specialization.
The static threat and adaptive request interfaces also name their state-only
predicates `StateInvariant`.

## Probability of eventual events

[`InfiniteEvents`](../../Dovetail/InfiniteEvents.lean) connects countable-state PMF
transitions to the actual infinite path measure. Let $\mu_t$ be the finite
endpoint law and $\mu_\infty$ the constructed path law. Suppose $P$ is absorbing:

$$P(x)\Rightarrow\forall y\in\operatorname{support}(K(x)),\ P(y).$$

Then `infinite_hitWithin` proves

$$\mu_\infty\{\rho\mid\exists i\le t,\ P(\rho(i))\}
=\mu_t\{x\mid P(x)\}.$$

If this endpoint probability is at most $b$ for every $t$,
`infinite_ever_bound` proves
$\mu_\infty\{\rho\mid\exists t,\ P(\rho(t))\}\le b$.
The proof establishes finite-prefix agreement and absorption from transition
support before using continuity of measure. Without absorption, uniformly small
endpoint probabilities alone do not imply a small probability of ever visiting
an event. The [Bitcoin race](../bitcoin/BITCOIN.md) supplies a concrete absorbing transition
and a harmonic-function bound; its external finite-law package is not treated as
proof of the full infinite path law.

## Agreement, finality and Byzantine behavior

`Agreement H decision` is **cross-time** agreement:

$$\forall t,u,\ i,j\in H,\ x,y,\quad
d(\rho(t),i)=\operatorname{some}(x)\land
d(\rho(u),j)=\operatorname{some}(y)\Rightarrow x=y.$$

`Finality` preserves each identified finalized value at every later time:
$\operatorname{finalized}(\rho(t),k,v)\Rightarrow
\forall u\ge t,\operatorname{finalized}(\rho(u),k,v)$.
`Temporal.persistent_of_step` and `finality_of_step` lift one-step preservation
to all later times. `agreement_of_persistence` consumes `Finality`; the existing
quorum and committee proofs use the local-step bridge.

`IrreversibleCompletion done` requires eventual completion **and persistence
from every occurrence**, and implies eventual permanent completion. The converse
fails if completion was already true and then revoked before the stable suffix.
`DistributedAtomicCommitment.irreversible_completion` derives this property for
each participant under its declared progress condition. It allows continued
service after completion; quiescence is a separate choice. `Termination done`
is the same contract (`termination_iff_irreversibleCompletion`).

Agreement alone need not prove that anyone decides. `EventuallyAlwaysAgrees`
asks that all honest views agree at every time after some point. Update delivery
and quiescent convergence are not specified by this predicate.

For adaptive corruption, [decision histories](../../Dovetail/Protocol/AdaptiveHistory.lean)
record actual declared decision events and the corruption set admitted before
their transition. `runRecorded_project` proves that instrumentation preserves
`Machine.run`. `HonestAtDecisionAgreement` retains decisions made before later
corruption; `CorrectProcessAgreement` supports the distinct forever-correct
interpretation. [Reachable examples](../../Dovetail/Examples/AuditRepairs/AdaptiveAgreement.lean)
accept corrupt garbage, reject prior honest disagreement under the stronger
interpretation, and demonstrate the difference between the two variants.

`ByzantineResistance f runs correct` quantifies over fault sets and all their
allowed traces:

$$\forall B,\ |B|\le f\Rightarrow\forall\rho\in\operatorname{runs}(B),
\operatorname{correct}(B,\rho).$$

The run family must include all intended adversaries and schedules. The
stateful operational adapter quantifies over arbitrary coalition memory and
policies; a theorem about one attack trace would be much weaker.

## Authentication, replay and atomic settlement

These are distinct predicates in [`Properties.Trace`](../../Dovetail/Properties/Trace.lean):

- **Authentication:** every `commit(k)` event at time $t$ has a matching
  `running(k)` event at some $u<t$. The key must encode identities, roles,
  session and payload. Injective authentication additionally assigns distinct
  witnesses to distinct commits with that key.
- **Replay resistance:** any two effect events with the same key have equal
  event indices. Repeated receipts or rejections are still allowed.
- **Atomicity:** participant effects are all-or-none at each state; every effect
  implies commitment, commitment implies every participant's effect, and abort
  excludes both commitment and effects. It is checked one state at a time, so
  effects may appear after an abort or vanish after a commit. `DurableAtomicity`
  adds stable decisions, which rules both out. Eventual resolution and temporal
  finality are separate requirements.
- **Exclusive resolution:** no transaction is committed at any time $t$ and
  aborted at any time $u$, with $t$ and $u$ unrelated. `ExclusiveAtEachInstant`
  is the weaker same-instant check, which accepts an abort followed by a commit.
- **Accountability:** the execution family is nonempty, every available piece of
  blaming evidence accuses only faulty identities, and a violation eventually
  yields available evidence blaming someone. This does not automatically prove
  counterfactual causality. `RepairModel` supplies a specific honest-baseline
  correction semantics: rerun with selected participants' behavior replaced by
  the fixed honest behavior. `MinimalRepair` requires an actual violation,
  successful repair, and failure of every proper subset. `CounterfactualAccountability`
  requires every violation to yield a nonempty blame result identifying exactly
  these minimal sets. A violation with no finite repair cannot silently receive
  an empty answer. This does not itself provide evidence availability or efficient
  blame computation.

[DistributedAtomicCommitment](../../Dovetail/Properties/Transactions.lean) adds
participant-indexed stable decisions, agreement, preparation before commit,
termination under each participant’s progress condition, and commit when all
prepare in a failure-free execution. Failure-free execution implies those
progress conditions; abort propagation is derived. The `GlobalCommitmentContract`
and `GlobalAtomicTransaction` adapters instead describe a single abstract global
decision; distributed implementations need a refinement to that abstraction.
Effects that become visible at different times do not satisfy the stronger
`Atomicity` visibility predicate. The component choices follow
[Gray–Lamport, §2](https://arxiv.org/pdf/cs/0408036); failure and timing assumptions
remain explicit inputs to each application.

Event-based properties require flattening simultaneous event lists into an
explicit event order. Resource bounds measure a declared cost projection; they
do not silently count network retries, bytes or wall-clock time.

## Perfect, statistical and differential privacy

Definitions: [`Properties.Privacy`](../../Dovetail/Properties/Privacy.lean).
Let $L(x)$ be the distribution of the **specified observation**, not necessarily
the entire internal state. Perfect privacy under public equivalence $\sim$ is

$$\forall x,y,\ x\sim y\Rightarrow L(x)=L(y).$$

Statistical privacy with parameter $\delta$ requires, for every event $B$, both
$L(x)(B)\le L(y)(B)+\delta$ and $L(y)(B)\le L(x)(B)+\delta$ for related inputs.
The code uses `PMF.toOuterMeasure` so every set of discrete outputs is an event.

Differential privacy uses a real $\varepsilon$ and an extended nonnegative real
$\delta$. For an explicit adjacency relation it is

$$\varepsilon\ge0\quad\land\quad
\forall x\mathrel{\sim_{\rm adj}}y,\ \forall B,\quad
L(x)(B)\le e^\varepsilon L(y)(B)+\delta.$$

The reverse inequality follows by swapping inputs only when adjacency is
symmetric. A result for selected outputs says nothing about unmodeled timing or
other side channels. Adaptive privacy must include the query/reply transcript,
adversary state and any released accounting information intended to be protected.

`Model.ConfidentialUntil releaseTime` quantifies over arbitrary coalition memory,
attacks, allowed environments and every horizon before release, comparing types
with equal permitted public information and equal coalition-owned types. Its
observed law includes coalition views and retained memory. Privacy after a public
release needs a relation allowing that disclosure, as in the auction example.

`ComputationalIndistinguishable` quantifies over a declared admissible
distinguisher family and negligible advantage. Admissibility needs a machine or
cost model; arbitrary extensional Lean functions do not define polynomial time.
The library's negligible bound is $|a(n)|\le1/(n+1)^c$ eventually, for every
natural exponent $c$.

For reviewed requests, prefer [`ReleasePolicy` and `Adjacency`](../../Dovetail/Privacy/Specification.lean)
with explicit public releases, meaningful alternatives and symmetric neighboring
records. [`AdaptiveReleasePolicy`](../../Dovetail/Privacy/AdaptiveSpecification.lean)
uses the adaptive runtime's complete observation log and retained memory.
[`Encoding.Indistinguishable`](../../Dovetail/Privacy/Computational.lean) instantiates
the entire finite polynomial-time machine class with a fixed random-bit oracle
and injective bounded encoding; its adapter to the semantic definition is proved.
[Negative examples](../../Dovetail/Examples/AuditExtensions/Privacy.lean) distinguish
narrow projections from complete observations and one-way bounds from symmetric
DP. These packages make choices explicit without replacing semantic review.

## Individual incentives and participation

Definitions: [`GameTheory`](../../Dovetail/GameTheory.lean),
[`OperationalContext`](../../Dovetail/OperationalContext.lean),
[`Bayesian`](../../Dovetail/Bayesian.lean), and mechanism-specific modules.
Write $\sigma[i\leftarrow\tau_i]$ for replacing one player's strategy.

An $\varepsilon$-Nash equilibrium satisfies $\varepsilon\ge0$ and

$$\forall i,\tau_i,\quad
U_i(\sigma[i\leftarrow\tau_i])\le U_i(\sigma)+\varepsilon.$$

Ordinary Nash sets $\varepsilon=0$. A dominant strategy must satisfy the
inequality against every profile of other strategies. In a direct mechanism,
dominant-strategy incentive compatibility (DSIC) specializes this to truth:

$$\forall i,\theta_i,b_{-i},b_i',\quad
u_i(\theta_i,M(\theta_i,b_{-i}))\ge
u_i(\theta_i,M(b_i',b_{-i})).$$

In the general Bayesian game, `ExPostIC` fixes opponents to their recommended
strategies at each type profile. In direct private-value mechanisms over the
full report/type domain it coincides with DSIC; the general interfaces do not
impose those restrictions. See [Bergemann–Morris, Appendix A.1](https://www.cs.cmu.edu/~sandholm/cs15-892F13/ex%20post%20implementation.GEB08.pdf).

Individual rationality compares the relevant truthful/equilibrium payoff to the
explicit outside option, often zero. `OperationalContext.IndividuallyRational`
and `Model.IndividuallyRational` read `context.outside i (θ i)` and compare it with
the honest profile's expected **actual execution** payoff at the declared horizon,
for every complete type profile and admitted environment. Expectation is over
execution randomness, not a prior over types, and the claim is not pathwise IR.
The sealed-auction certificate uses this adapter under
`participation/execution-outside-option`. Raising only its reservation utility
from zero to one rejects participation at all-zero values, while the exact same
arbitrary-memory incentive proof still applies.

Quasilinear mechanisms typically use
$u_i=v_i(\text{allocation})-p_i$; fees, delays and externalities change the claim.
`Model.Incentive idle ε` quantifies over randomized unilateral attacks with
arbitrary private memory, active at every round. Honest and attacked payoffs use
the same context's environment, horizon and utility; every attack must have a
summable payoff. `Model.SupportedIncentive` restricts types to the prior's support.
`Model.ViewIncentive` is the explicitly weaker current-view `RobustNash` adapter.
The sealed auction and shared sealed-mechanism proofs now instantiate the generic
memory property rather than restating its quantifiers locally.

[Participation](../../Dovetail/Participation.lean) compares an actual unilateral
alternative at the same opponents’ profile. `OpportunityIR` permits a
profile-indexed reservation utility. `Sealed.AbstentionIR` compares the truthful
outcome with the actual missing-report outcome, and follows from the sealed
mechanism’s dominance theorem. The combinatorial-auction certificate now names
this obligation. Zero-normalized IR remains useful but is not automatically an
abstention guarantee; the subsidized-abstention regression distinguishes them.

## Equilibrium implementation

[`Implementation.Specification`](../../Dovetail/Principals.lean) binds one solution
concept, outcome map and goal predicate. `Weak` requires an equilibrium achieving
the goal; `Full` requires equilibrium existence and the goal at **every**
equilibrium. `full_implies_weak` and `transport_full` use this same interface.
This implements a goal predicate; it does not assert that every accepted outcome
is realized or enlarge the underlying strategy space.
[Congestion](../../Dovetail/Examples/Congestion.lean) is the concrete caller: its
cost-10 equilibrium establishes `Weak`, while its cost-12 equilibrium refutes
`Full` for the cost-at-most-10 goal. The duplicate game-level predicates have
been removed. An empty equilibrium set fails `Full`.

## Coalition resistance: three different targets

Fix a nonempty coalition $C$, truthful baseline utilities $U_i$, and attacked
utilities $U_i'$ with outsiders fixed. A bound $|C|\le k$ may restrict the
coalitions; some example theorems cover every size.

| Concept | What the theorem rules out |
| --- | --- |
| `StrongNash` | $\forall i\in C,\ U_i'>U_i$ |
| `ParetoCoalitionResistant` / `NoParetoGain` | $(\forall i\in C,\ U_i'\ge U_i)\land(\exists i\in C,\ U_i'>U_i)$ |
| `TransferableCoalitionResistant` / `CoalitionModel.Transferable` | $\sum_{i\in C}U_i'>\sum_{i\in C}U_i$ |

The generic [`CoalitionModel`](../../Dovetail/GameTheory.lean) permits arbitrary
deviation spaces, so a model can use correlated stateful controllers rather than
only replacement profiles. `NoMemberGain` bounds each member's attacked payoff
individually and implies both no Pareto gain and no transferable gain.

The [shared infrastructure example](../guides/SHARED_INFRASTRUCTURE.md) proves no Pareto
gain for arbitrary coalitions at each fixed true value profile, including
correlated randomized attacks and their expected utilities. For coalitions made
entirely of truthful beneficiaries, it proves the stronger individual bound and
therefore resistance to balanced internal transfers. The restriction matters:
the repo proves an attack that bribes an otherwise unserved participant.
An expectation over attack randomness at fixed values does not imply a guarantee
for agreements made before uncertain values are drawn.

## Proportional representation in public budgeting

For nonnegative integer project costs and additive reported scores, write
`C(T)` for bundle cost, `u_i(T)` for voter utility, `B` for the treasury budget,
and `n > 0` for the original electorate size. Full Justified Representation is:

\[
\forall S\ne\varnothing, T, \beta\in\mathbb N,\quad
n C(T)\le |S|B\ \land\ (\forall i\in S, u_i(T)\ge\beta)
\ \Longrightarrow\ \exists i\in S, u_i(W)\ge\beta.
\]

The quantification includes every group, including overlapping groups, and every
alternative bundle. The guarantee is for some member of each qualifying group.
It is a fairness criterion at a fixed reported profile; it does not assert that
strategic reporting is unprofitable. The [budgeting development](../research/PARTICIPATORY_BUDGETING.md)
proves an executable allocation satisfies FJR together with budget feasibility
and exhaustiveness, derives approval EJR, and gives a profitable misreport.

## Reading a certified claim

For each result, identify: the execution law or trace set; the observer; the
quantified private inputs, deviations and schedules; the utility or cost; the
premises; and the exact horizon. Then locate the theorem through the
[protocol catalog](PROTOCOL_CATALOG.md). Requirements named `boundary/...` or
`mutation/...` often certify counterexamples, not successful protocol guarantees.

`ComplexityBound` requires a nonempty run family at every size beyond its
asymptotic threshold. `ByzantineResistance` requires a nonempty execution family
for every permitted fault set. These witnesses prevent empty-model proofs; they
do not establish that the modeled runs include every real attack.

## Continuation and counterfactual semantics

[`RankedGame.SubgamePerfect`](../../Dovetail/PerfectInformation.lean) applies to
terminating deterministic games with public states and pure contingent policies.
A decreasing rank proves the evaluator reaches a terminal state. For every
state $s$, define $U_i^s(σ)$ by executing the actual transitions to termination.
The property is

$$\forall s,i,τ_i,\quad U_i^s(σ[i\leftarrow τ_i])\le U_i^s(σ).$$

States off the candidate's path are included. Chance and imperfect information
use the separate `FiniteExtensive` assessment semantics. The assurance example
now proves that its compact continuation payoff tables equal execution-derived
utilities and instantiates this operational subgame property. Its funding and
all-decline counterexample results remain proved.

`ContinuationNash` is an algebraic helper over a family of games; it makes no
assertion that those games are actual subgames. The former unconstrained
`KTResilient` name is replaced by `Schemas.KTIncentiveBound`, an explicit relative
payoff schema. It has no production protocol proof, and should not be reported as
an implemented operational guarantee against joint rational/Byzantine behavior.


## Evidence, execution and scope

[CoalitionCoverage](../../Dovetail/CoalitionCoverage.lean) transfers no-member-gain
and transferable-utility bounds when every precise deviation has one abstract
representative bounding all members together. `FaithfullyRepresents` requires
payoff equality. [AssuranceCoverage](../../Dovetail/Examples/AssuranceCoverage.lean)
instantiates both pure coverage and a bound for actual randomized arena attacks,
with arbitrary attacker memory and summable terminal utilities. Its baseline
utility 6 is the all-join, no-timeout, four-round game; arbitrary environment or
early-horizon attack bounds do not by themselves establish equilibrium in a
different operational context.

[ControllerLift](../../Dovetail/ControllerLift.lean) embeds scheduled controllers
with requester-fixed memory types and initialization law into ordinary profiles.
The proof preserves the complete original history and retained-memory law.
Observers see only their own memory plus their original view and activation bit;
the environment retains its original observation. Every controller move policy
with that initialization has an exact embedding. Arbitrary lifted profiles may
also act while inactive, so their deviation class is an over-approximation.
Changing initialization or leaking other players’ memory is not covered by the
bridge. [RetainedCoin](../../Dovetail/Examples/AuditRepairs/RetainedCoin.lean) uses the
ordinary fixed-interface certificate to check a genuinely random reused bit.

[LeaderElectionCertificate](../../Dovetail/Examples/LeaderElectionCertificate.lean)
proves that its own arena’s state law equals the four-coin recursion, then uses
that bridge for the finite failure probability and measure-zero perpetual
failure. Finite-time failure remains positive. Fresh independent randomness is
part of the substrate, and no asynchronous Byzantine agreement claim follows.

[PrivacyScope](../../Dovetail/Protocol/PrivacyScope.lean) distinguishes bounded from
all-time confidentiality over the complete declared transcripts, fixed own
inputs and retained attacker memory. The all-time statement implies the bounded
one. Both threat interfaces define `BoundedConfidentiality` directly;
`ReleasePolicy` and `AdaptiveReleasePolicy` use it and still require meaningful
secret alternatives.

Selected [catalog](PROTOCOL_CATALOG.md) entries carry evidence-kind and scope
notes. These labels do not restrict the open Lean `Prop` requirement language.
For the implementation and caller map, see the
[final-audit follow-up](../../audits/IMPLEMENTATION_2026-10-12.md).
