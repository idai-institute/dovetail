# The formalization

The [original formalization](../ORIGINAL_FORMALIZATION.md) is the design reference.
This guide explains the implemented semantics; links point to the definitions
that settle details. The basic discrete model uses probability mass functions
(`PMF`), with additional measure and infinite-execution foundations described below.

## Arena: what the world can do

An [`Arena n`](../../Dovetail/Core.lean) specifies a fixed set of participants
$N=\{0,\ldots,n-1\}$ and the following data:

| Mathematical notation | Lean field | Meaning |
| --- | --- | --- |
| $S$ | `State` | Global substrate state |
| $A_i$, $E$ | `Action i`, `EnvAction` | Participant and environment actions |
| $\Theta_i$ | `PrivateType i` | Private inputs or economic types |
| $V_i$, $V_E$ | `View i`, `EnvView` | Information available to each actor |
| $\mu_0(\theta)$ | `initial` | Initial state law, parameterized by private types |
| $K(s,e,a)$ | `step` | Law of next state and emitted event list |
| $o_i(h)$, $o_E(h)$ | `observe`, `envObserve` | Projections of execution history |

A history contains the initial state and completed rounds, including environment
action, joint participant action, events and resulting state. Internally its
round list is reversed; the API supplies chronological event projections.
History is the semantic record, not automatically information visible to a player.

## Strategies and one round

A view-based strategy is a kernel
$\sigma_i:\Theta_i\times V_i\to\mathrm{PMF}(A_i)$; an environment policy is
$\eta:V_E\to\mathrm{PMF}(E)$. Given history $h$ and types $\theta$, `Arena.next`:

1. Samples $e\sim\eta(o_E(h))$.
2. Samples participant actions independently, $a_i\sim\sigma_i(\theta_i,o_i(h))$.
3. Samples $(s',\mathit{events})\sim K(\operatorname{current}(h),e,a)$.
4. Appends the resulting round to the history.

Both environment and participants observe the **same pre-round history**. The
fresh environment action is not implicitly revealed to participants before they
act. Correlated behavior requires an explicit shared signal or joint coalition
kernel. Conditional on the history, the ordinary profile sampler is a product law.

Writing `bind` for probabilistic sequencing, finite execution is:

$$R_0=\mu_0(\theta).\operatorname{map}(\operatorname{start}),\qquad
R_{t+1}=R_t.\operatorname{bind}(\operatorname{next}_{\theta,\sigma,\eta}).$$

`Arena.run` retains full histories. A privacy or payoff theorem selects a
projection of this actual law; it should not substitute an unrelated abstract
distribution without a connecting theorem.

## Private memory and adversarial coalitions

[`Controllers`](../../Dovetail/Controllers.lean) extend view strategies with an
initial private-memory distribution and stateful action/memory transitions.
Memory is retained even when an actor is inactive. This supports adaptive
randomized behavior across activations.

A coalition policy pools the members' types and views, keeps arbitrary shared
private memory, and samples their actions jointly. This admits correlated
attacks; merely quantifying over independent per-player strategies would not.
[`Controllers`](../../Dovetail/Controllers.lean) and
[`OperationalContext`](../../Dovetail/OperationalContext.lean) connect those attacks
to executions, confidentiality, Byzantine behavior and utilities. Honest outsiders,
activation rules and allowed environment policies are explicit parameters.

## Executions, time and fairness

Finite-horizon distributions support quantitative probabilities and expected
payoffs. Trace specifications use $\rho:\mathbb N\to S$ (or histories) and
quantify over a declared set of infinite executions. A supported path is not
automatically a positive-probability singleton infinite trace.

[`Temporal`](../../Dovetail/Temporal.lean) supplies temporal operators and termination
rules. [`InfiniteBridge`](../../Dovetail/InfiniteBridge.lean) and related bridge modules
connect finite dynamics to infinite paths.
[`InfiniteEvents`](../../Dovetail/InfiniteEvents.lean) additionally proves full finite-prefix
PMF agreement and transfers uniform bounds on absorbing events to infinite
eventualities; [`KernelArena`](../../Dovetail/KernelArena.lean)
supports measure-valued dynamics. These are distinct APIs, not a claim that every
finite DSL theorem already generalizes to arbitrary measurable systems.

Asynchronous delivery and processing are modeled in
[`Protocol.Async`](../../Dovetail/Protocol/Async/Execution.lean). Fairness restricts the allowed
infinite runs. It must be supplied for liveness results that need it; it cannot
be inferred from a safety invariant. Eventual service under fairness alone gives
no uniform numerical deadline.

## Utilities and solution concepts

For an execution-derived utility $u_i(\theta,h)$, expected utility has the form

$$U_i(\sigma;\theta,\eta,t)
=\sum_h R_t^{\theta,\sigma,\eta}(h)\,u_i(\theta,h).$$

The library requires summability/integrability evidence where its expectation
theorems need it. A prior over types, an execution horizon, allowed environments,
outside options and payoff bounds belong to the chosen operational context.
Fixed-type, prior-averaged and interim incentives are different statements.
The [property reference](PROPERTY_REFERENCE.md) gives the main inequalities.

## Programs, models and certificates

The [DSL](DSL_REFERENCE.md) provides typed clients, stateful services, local
participant processes and concurrent task semantics. It is embedded in Lean;
there is no separate text-to-protocol compiler or automatic proof generator.

[`Verification.Model`](../../Dovetail/Protocol/Verification.lean) collects an arena,
operational context, honest profile and substrate description. A bundle has a
nonempty list of uniquely named requirements. Its certificate is exactly:

$$\operatorname{Certificate}(B)
\;\equiv\;\forall r\in B.\operatorname{requirements},\ r.\operatorname{statement}.$$

A requirement's statement is an arbitrary Lean proposition. Common adapters
such as `Model.HistorySafety` tie it to actual runs, but the extensible requirement type
does not itself force every proposition to concern the chosen model. Reviewing
the formalization remains necessary. The CLI verifies the exact certificate
type and audits its proof dependencies; names and prose are not proof evidence.
For synthesis, seal a requester-owned `Verification.Specification` before the
candidate is authored and pass its independently retained digest to the CLI.
The checker then also matches the exact requirements against that request. See
[request binding and its trust boundary](../audits/VERIFICATION.md#requester-owned-specifications).

## Three different kinds of trust

1. **Logical foundations:** the production audit permits `propext`,
   `Classical.choice` and `Quot.sound`. Unfinished proofs, `sorryAx`, native
   decision axioms and extra logical axioms are rejected by the audit.
2. **Model premises:** authenticity, fairness or a utility interpretation are
   ordinary typed predicates supplied to conditional theorems. Assumption packages
   organize those predicates; policies allow or ban their use. Allowing a premise
   does not prove it. [Assurance](ASSUMPTIONS.md) also separates internally proved
   facts and checks joint premise inhabitation for its chosen subject type.
3. **Realization:** a machine, network, storage system or economic population
   must actually satisfy the model's contracts. An abstract proof does not
   establish physical tamper resistance, cryptographic security or human utility.

The current [readiness assessment](../audits/READINESS.md) and [recorded validation](../../VALIDATION.md)
give the evidence and remaining boundaries for this repository.
