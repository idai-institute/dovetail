# Dovetail: protocol semantics, properties, and proof obligations

Mathematical design note, 14 September 2026.

**Proof status:** This note gives mathematical definitions, proofs, and an implementation architecture. The results have not been checked in Lean. It does not establish correctness of an existing Dovetail implementation.

## 1. Recommended foundation

Use **open probabilistic channel machines with explicit observations**, interpreted as an **imperfect-information stochastic game**. Keep the channel-machine representation as the language for constructing protocols; derive the game from its operational semantics. Use several property interfaces over this one semantics.

This extends the concurrent channel-based state machines and vertical primitives in the attached Dovetail grant proposal, especially Sections 1.3.1, 1.3.2, and 1.7. Three additions are essential: an information interface for each participant, an explicit space of possible deviations, and a separately specified environment/scheduler.

The closest established starting point on the distributed-systems side is probabilistic I/O automata. Task-PIOAs are particularly relevant because they address the information leaks introduced by unrestricted schedulers. Their specific oblivious task scheduling discipline is one possible instance; Dovetail should parameterize the scheduler's observations and capabilities instead of imposing that discipline on every application. [Canetti et al., *Task-Structured Probabilistic I/O Automata*](https://groups.csail.mit.edu/tds/papers/Lynch/JCSS-task-PIOA.pdf).

The representation should distinguish four objects:

| Object | Meaning |
|---|---|
| Arena | What actions, observations, randomness, and state changes are physically possible under the chosen substrate assumptions. |
| Protocol | The arena together with a recommended strategy/controller for each participant. |
| Context | Types, prior if needed, utilities, outside options, faults, environment assumptions, and allowed deviations. |
| Contract | A proposition about the protocol in that context, together with a proof. |

An auction cannot be incentive compatible independently of bidders' utility models. A network protocol cannot guarantee delivery independently of its network assumptions. These dependencies should be explicit arguments of the theorem, not prose attached after verification.

## 2. An exact discrete semantic core

### 2.1 Arena

Let participants be a finite set \(N=\{1,\ldots,n\}\). Let \(0\) denote the environment, which can include network scheduling, delivery, external inputs, and explicitly modeled faults. Use a countable state space and countable action and observation spaces initially. Finite-state fragments will add stronger restrictions.

An arena is

\[
\mathcal A=(N,S,\Theta,\mu_0,(A_i)_{i\in N\cup\{0\}},K,E,(\operatorname{view}_i)_i).
\]

Here:

- \(\Theta=\prod_i\Theta_i\) is the space of private type profiles. Types can describe values, costs, preferences, or private inputs. In the initial discrete core these spaces are countable.
- \(\mu_0(\theta)\in\mathcal D(S)\) initializes the system for a fixed type profile. A Bayesian context additionally supplies a prior \(\pi\in\mathcal D(\Theta)\).
- \(A_i\) is the physical action interface for participant \(i\), including silence, malformed submissions where relevant, and aborts.
- \(E\) is an event alphabet. Events can include invocation, response, send, delivery, acceptance, evidence publication, settlement, and corruption.
- \(\mathcal D(X)\) denotes discrete probability distributions over \(X\). Finite-support distributions with rational probabilities are a convenient executable fragment.
- The transition kernel is

\[
K:S\times A_0\times\prod_{i\in N}A_i\longrightarrow\mathcal D(S\times E^*).
\]

- \(\operatorname{view}_i\) maps finite global histories to the information actually available to \(i\). Its output includes the player's own type, observed messages, remembered actions, and any locally retained randomness.

Probability mass is normalized: \(\sum_{s',e}K(s,a_0,a_N)(s',e)=1\). A deterministic step is a point distribution. Termination is represented by an absorbing state, rather than by deleting probability mass.

Action types can remain state independent, with unavailable/invalid actions mapped to rejection or no effect. Alternatively use enabled-action sets, but require them to agree on histories with identical views. Otherwise the enabled-action menu itself either leaks hidden state or makes observation-based strategies ill defined. A low-level byte channel plus a verified parser makes malformed inputs explicit; a typed channel by itself only rules out malformed payloads at the abstract interface.

The kernel is the substrate's transition law, not a rule that agents are assumed to obey. An agent controls its own decisions and local computation. It cannot overwrite another participant's private state or a protected ledger unless the context grants that capability. A corruption action changes the relevant capabilities and observations when adaptive corruption is modeled.

### 2.2 Channel-machine presentation

A useful product-state presentation is

\[
S\subseteq
\left(\prod_i L_i\right)
\times\left(\prod_{c\in C}\operatorname{Queue}(\operatorname{Msg}(c))\right)
\times W\times\mathsf{Clock}\times\mathsf{Resources}.
\]

\(L_i\) contains local machine configurations; \(W\) contains shared objects such as escrow balances, registers, or an append-only log. A channel has an endpoint/capability specification, a message type, and a delivery policy. FIFO, unordered, lossy, private, authenticated, and broadcast channels are different primitives or different assumptions, not synonyms for the same queue.

An arbitrary deviator may replace its recommended local controller and use arbitrary private memory. The model must not force its local state evolution to match the honest algorithm. Protected state, parsers, and channel access checks are enforced by the substrate or are explicit assumptions about it.

Typical constructors are local computation, sampling, send, receive, branching, waiting, fork/join, parallel composition, name restriction, and access to a specified shared object. Atomic transactions, reliable broadcast, commitments, signatures, and trusted clocks are stronger primitives with their own assumptions and implementation obligations. They do not follow from ordinary message passing.

For asynchronous execution, an explicit scheduling phase activates a participant or delivers an already-sent message. For simultaneous decisions, the kernel consumes a joint action whose components were chosen without observing the other players' current actions. A sequential encoding of simultaneous decisions is valid only if its intermediate actions remain unobservable to later choosers.

This is ordinary discrete interleaving semantics. Weak memory, physically continuous evolution, and quantum systems need richer substrates if their details matter. Most classical digital interaction protocols can be represented with countable configurations and explicit messages; this is an expressiveness observation, not a claim that verification is decidable.

### 2.3 Strategies and information

A global history has the form

\[
h_t=s_0a^0e^0s_1\cdots a^{t-1}e^{t-1}s_t.
\]

Write \(h\sim_i h'\) when \(\operatorname{view}_i(h)=\operatorname{view}_i(h')\). An admissible behavioral strategy is

\[
\sigma_i:\mathsf{View}_i\to\mathcal D(A_i).
\]

Equivalently, a strategy on global histories must satisfy

\[
h\sim_i h'\implies\sigma_i(h)=\sigma_i(h').
\]

This condition prevents strategies from reading private bids, hidden coins, or future messages. Perfect recall means players retain their previous observations and actions; it does not mean they see the global history. Unobserved internal transitions should not silently become observable clock ticks. The observation projection must erase them unless the actual participant can detect them.

The environment also has an observation-based, nonanticipating strategy \(\eta\). If a scheduler can see a secret bit and choose which of two public messages arrives first, it can reveal the bit through order. Declaring the message payloads private does not prevent that channel. This is precisely the kind of problem motivating task-PIOAs. [Canetti et al.](https://groups.csail.mit.edu/tds/papers/Lynch/JCSS-task-PIOA.pdf).

The recommended protocol is a profile \(\sigma^*\). Fixing \(\theta,\sigma,\eta\) determines a probability measure

\[
\operatorname{Run}_{\mathcal A}(\theta,\sigma,\eta)
\]

on infinite executions, with terminated executions padded by absorbing steps. Finite prefix probabilities are given by multiplying the initial, action-choice, and transition probabilities; the consistent prefix laws determine the infinite path measure. A Bayesian run also averages over \(\pi\).

The global state may be perfectly known to the prover. It must not therefore be available to the strategies being quantified over.

### 2.4 Correlation and coalitions

Independent behavioral strategies give independent current private action draws conditional on their local views. Shared randomness and correlated recommendations must be represented explicitly by a device or prior signal.

The deviation interface for a coalition \(C\) must declare how its members coordinate. Possibilities include local strategies with pre-shared randomness, explicit additional communication channels, or a centralized coalition controller seeing pooled information. The last option is a stronger attacker when instantaneous sharing is not physically available. Proving security against it can be useful, but a counterexample using it may not be implementable in a weaker communication model.

Keep arbitrary Byzantine deviations separate from rational deviations. A Byzantine participant has no utility-maximization restriction. A rational participant ranges over strategies when checking whether deviation is profitable.

### 2.5 Utilities, time, and resources

For integrable utility \(u_i\), define

\[
U_i(\theta,\sigma,\eta)
=\mathbb E_{\operatorname{Run}_{\mathcal A}(\theta,\sigma,\eta)}
[u_i(\theta,\rho)].
\]

Useful utility instances are terminal value minus payment and cost, discounted cumulative reward, or a specified long-run payoff. Define payoffs for abort, timeout, and nontermination explicitly. Either establish integrability or use an ordered extended-value formulation that avoids undefined expressions such as infinity minus infinity.

Record resource costs as a vector of money, messages, bytes, computation steps, storage, and elapsed time. These quantities are independent of utility: a hard memory bound is a safety constraint even if memory does not affect anyone's preferences.

A transition-count bound is not automatically a wall-clock bound. To prove complexity, use a family \(P_n\) and a faithful cost interpretation, then prove a bound such as

\[
\sup_{x\in X_n,\eta,\tau}\mathbb E[C(\rho)]\le c n\log n.
\]

Specify which input domain and behaviors the supremum covers. Honest-party work under an attacker is different from total attacker work. Modeling arbitrary local computation as a unit-cost atomic transition cannot support a bit-complexity theorem about that computation.

Computational game theory needs one further layer: strategies are machines/programs with a cost semantics or a complexity restriction. Extensional maps from views to action distributions do not distinguish two algorithms computing the same map at different costs. [Halpern and Pass, *Game Theory with Costly Computation*](https://arxiv.org/abs/0809.0024).

## 3. Contracts and the role of logic

A semantic contract is a predicate

\[
\mathsf{Contract}:\mathsf{Protocol}\to\mathsf{Context}\to\mathsf{Prop}.
\]

Use typed constructors for recurring predicates: invariants, response obligations, expected-cost bounds, history refinement, equilibrium conditions, and view-distribution relations. These can be shallow Lean definitions before introducing any embedded temporal logic.

LTL and probabilistic temporal logic are useful front ends for trace assertions. ATL and rPATL describe strategic ability. Strategy quantification and equilibrium predicates compare outcomes under different strategy assignments. Hyperlogics and relational logics describe relationships between runs or views. None needs to define the protocol object itself.

In particular,

\[
\exists\sigma_C\;\forall\sigma_{-C}:\Pr[\varphi]\ge p
\]

asks whether a coalition can enforce an objective. It does not by itself say that every player is best responding in a specified profile. PRISM-games has explicit extensions for equilibrium properties in addition to its zero-sum rPATL objectives. [PRISM-games property specification](https://www.prismmodelchecker.org/games/properties.php).

Quantifier order is part of the contract. Existence of a response chosen separately for every hidden type does not imply the existence of one observation-respecting response usable without knowing that type. Similarly, verifying fixed \(\sigma^*\) differs from synthesizing a profile that could enforce a property.

For Byzantine safety, one useful contract is

\[
\forall B\subseteq N,\ |B|\le f,\quad
\forall\tau_B,\eta\in\mathcal E:\quad
\Pr_{\operatorname{Run}(\theta,\tau_B,\sigma^*_{-B},\eta)}[G\,I]=1.
\]

Quantify \(\theta\) over the declared input domain. For pathwise safety, quantify over all admitted executions instead. A probabilistic failure bound replaces the right side with \(1-\delta\).

For liveness, choose all-path, almost-sure, finite-expected-time, or tail-bound semantics. They are different. A process that repeatedly flips a fair coin until heads terminates almost surely, but has a nonterminating all-tails execution and no deterministic step bound.

## 4. Coverage of the requested traditional properties

In this table, an execution includes the joint system state and all participants' events. Comparing two clients within that execution is not automatically a hyperproperty. A history with an existential sequential explanation is still a predicate on that one history. Hyperproperties, in their standard sense, constrain sets of possible traces. [Clarkson and Schneider, *Hyperproperties*](https://www.cs.cornell.edu/fbs/publications/Hyperproperties.JCS.pdf).

| Property | Precise target in this model | Principal proof route and qualifications |
|---|---|---|
| Safety | Every admitted execution stays in an invariant \(I\), or has bad-event probability at most \(\delta\). | Induction, invariant strengthening, reachability, probabilistic bounds. |
| Liveness / termination | \(F\,\mathsf{done}\), or each uniquely identified pending request eventually receives the specified response. | Well-founded rankings, fairness arguments, drift/supermartingale bounds. Almost-sure termination is weaker than termination on every execution. |
| Consistency / agreement | Honest decisions for the same instance agree; eventual convergence is a separate condition. | Joint-state invariant. \(GF(x_i=x_j)\) only says equality recurs; \(FG(x_i=x_j)\) says it eventually persists. Continuous writes may require a different eventual-consistency specification. |
| Byzantine resistance | The chosen correctness assertion holds for every admitted deviation of up to \(f\) parties. | Universal quantification over attackers plus ordinary safety/liveness proofs. This is not intrinsically a hyperproperty. |
| Availability | Every eligible honest request receives service under specified delivery, capacity, and server assumptions. | Request-indexed progress. A generic error response does not establish useful availability. |
| Authentication | An acceptance/commit event has a matching authorized peer event with matching identities, session, message, and context. | Correspondence invariants. Injective agreement additionally requires distinct accepts to match distinct sessions/events. Computational authentication needs a forgery reduction. |
| Non-repudiation | A verifier accepts evidence only for the claimed action, and required evidence eventually becomes available to the specified observer. | Evidence soundness plus completeness/progress. Merely generating a value named “evidence” proves neither attribution nor transferability. |
| Accountability | No honest party is falsely blamed, and specified violations eventually yield appropriate blame. | Evidence invariants and completeness. Causal or minimal-culprit notions additionally require a counterfactual semantics. |
| Scheduling fairness | Continuously enabled actions eventually execute (weak fairness), or repeatedly enabled actions execute sufficiently often (strong fairness). | Explicit environmental or local scheduling assumptions. These must not be assumed for Byzantine voluntary cooperation. |
| Service fairness | Each admitted request is eventually processed, or receives an explicit fair-share guarantee. | Queue discipline, ranking by earlier outstanding work, capacity assumptions. Separate from scheduling fairness, allocation fairness, and fair exchange. |
| Censorship resistance | A persistently eligible action cannot be suppressed indefinitely by the specified coalition. | Strategic liveness under a network/adversary model. Assuming the target request is delivered and accepted is circular. |
| Equivocation resistance | Honest observers cannot accept conflicting statements/certificates for the same slot; or conflicting statements create verifiable evidence. | Quorum intersection or evidence soundness. Signatures can expose double signing; they do not stop a Byzantine signer from producing two signatures. |
| Fork consistency | Each client has a legal view; shared operations require compatible prefixes, according to the chosen fork notion. | Existence of per-client views of one joint history. Fork-linearizability adds real-time ordering to the view obligations. |
| Linearizability | Every concurrent history admits a legal sequential explanation preserving each process's history and real-time precedence, with pending invocations handled by a legal completion. | Simulation, linearization points, or more general history/refinement proofs. It is a history safety property, not inherently a hyperproperty. |
| Serializability | The committed transaction history is equivalent, under a specified observation relation, to a serial transaction history. | Serial explanation or a suitable serialization-graph theorem. Acyclicity of the conflict graph characterizes conflict serializability, not every broader definition of serializability. Strict serializability also preserves real-time order. |
| Atomicity | Transaction effects are all-or-nothing according to the abstract specification; aborted transactions leave no committed partial effects. | Ledger/object invariant or transactional refinement. \(G(start\to F(commit\lor abort))\) expresses resolution, not atomicity. Distributed atomic commit and fair exchange require their own precise variants. |
| Idempotence | Repeating the same operation identifier has the same specified externally visible effect as one execution. | Algebraic law for a state transformer or equivalence of histories. Whole-state equality may be too strong if retries append audit events; stochastic operations need equality of relevant distributions. |
| Replay resistance | A previously consumed authenticator/request cannot authorize a second effect. | Used-nonce/session invariant and at-most-once effect. Receiving duplicate packets can be legal and necessary for retries. |
| Freshness | Accepted data meets a declared age, epoch, sequence, or challenge-response requirement. | Explicit clock or ordering invariant. Timestamp-based freshness requires clock assumptions. |
| Monotonicity | An application projection \(g(s)\) grows in a specified partial order: \(g(s)\preceq g(s')\) on every step. | Local transition proof; join-semilattice updates are a useful instance. This differs from monotone allocation rules in mechanism design. |
| Finality | Once finalized, a value/log prefix remains fixed in the relevant future states; probabilistic finality bounds its later reversal probability. | Absorbing-decision or prefix invariant; probability bounds for probabilistic settlement. Local irrevocability alone does not imply agreement between replicas. |
| Resource boundedness | Every execution respects a hard resource budget, or expected/quantile cost meets a bound. | Counters and invariants, potential functions, reward bounds. Hard and expected bounds are different contracts. |
| Time boundedness | Completion occurs within \(k\) modeled steps/time units, or a probabilistic deadline bound holds. | Bounded temporal property plus a faithful time model. |
| Time / communication complexity | A parameterized protocol family has a uniform asymptotic bound in input size, players, security parameter, or message size. | Induction, recurrence, amortization, drift, and implementation cost refinement. |

For the history definitions, see [Herlihy and Wing, *Linearizability*](https://cs.brown.edu/people/mph/HerlihyW90/p463-herlihy.pdf) and the per-client view definition in [Cachin and Ohrimenko, *Verifying the Consistency of Remote Untrusted Services with Conflict-Free Operations*](https://arxiv.org/abs/1302.4808). Formal accountability has several useful strengths; [Kuesters, Truderung, and Vogt](https://eprint.iacr.org/2010/236) provide both symbolic and computational interpretations.

An environment assumption must be independently meaningful and satisfiable. A theorem whose assumptions include its desired delivery/service guarantee can be vacuous. Timeouts can establish eventual resolution by abort, but they cannot establish successful exchange under every adversarial behavior.

## 5. Game-theoretic contracts

### 5.1 Nash, Bayesian, ex-post, and dominant-strategy guarantees

With the context and environment fixed, \(\sigma^*\) is an \(\varepsilon\)-Nash equilibrium when

\[
\forall i,\tau_i:\quad
U_i(\tau_i,\sigma^*_{-i})-U_i(\sigma^*)\le\varepsilon.
\]

For private types, interim Bayesian incentive compatibility is

\[
\forall i,\theta_i,\tau_i:\quad
\mathbb E_{\theta_{-i}\sim\pi(\cdot\mid\theta_i)}
\left[U_i(\theta,\tau_i,\sigma^*_{-i})-U_i(\theta,\sigma^*)\right]
\le\varepsilon,
\]

for types with positive prior probability in the discrete model. An ex-post version imposes the corresponding inequality for every full type profile while keeping other participants at their recommended type-dependent strategies. Such an ex-post test is stronger; it does not grant strategies access to the other participants' types during execution.

Dominant-strategy implementation instead requires

\[
\forall i,\theta,\tau_i,\sigma_{-i}:\quad
U_i(\theta,\sigma_i^*,\sigma_{-i})
\ge U_i(\theta,\tau_i,\sigma_{-i})-\varepsilon.
\]

For a direct-revelation mechanism, the recommendation is truthful reporting and the familiar DSIC definition follows. For a multi-round protocol, \(\tau_i\) includes alternative timing, silence, abort, and communication behavior allowed by the arena. Proving truthfulness against alternative numeric reports alone establishes a theorem about the reporting game, not automatically the complete network protocol.

If the environment is uncertain, explicitly choose a fixed stochastic environment, pointwise robustness to every admissible \(\eta\), or a specified worst-case utility criterion. In the pointwise version, compare baseline and deviation under the same environment policy. A reactive policy can take different actions when observations differ. The difference of two worst-case values is a different contract.

### 5.2 Individual rationality

Interim IR compares the recommended utility after observing one's type with the utility of the declared outside option. Ex-ante IR averages before learning the type; ex-post IR is pointwise in types and expected over remaining protocol randomness; an every-realization participation guarantee is stronger still.

If abstention is an allowed deviation and always provides outside utility \(u_i^{out}(\theta_i)\) against the recommended opponents, \(\varepsilon\)-Bayesian IC immediately gives

\[
U_i(\sigma^*\mid\theta_i)\ge u_i^{out}(\theta_i)-\varepsilon.
\]

**Proof.** Substitute the abstention strategy into the IC inequality. The same argument works at whichever information stage the equilibrium and outside-option guarantee share. An ex-ante inequality does not establish interim IR.

This is a useful modeling discipline: make joining, leaving, and defaulting explicit actions so the engine cannot hide them outside its deviation quantifiers.

### 5.3 Collusion

Let \(\Delta_i(C,\tau_C)=U_i(\tau_C,\sigma^*_{-C})-U_i(\sigma^*)\). Specify the desired convention rather than storing one ambiguous “collusion resistant” flag.

| Convention | Condition for every nonempty \(C\) with \(\lvert C\rvert\le k\) and every allowed \(\tau_C\) |
|---|---|
| No coalition makes all members strictly better off | \(\neg[\forall i\in C:\Delta_i>0]\). |
| No Pareto-improving coalition | \(\neg[(\forall i\in C:\Delta_i\ge0)\land(\exists i\in C:\Delta_i>0)]\). This is stronger than the preceding convention. |
| No member benefits from a joint deviation | \(\forall i\in C:\Delta_i\le0\). Stronger again; useful when some coalition members may sacrifice themselves. |
| Transferable-utility coalition | \(\sum_{i\in C}\Delta_i\le0\), provided internal transfers are feasible, costless, and unrestricted enough to redistribute gains. |

Add an explicit tolerance for approximate versions. Budget limits, bribes from outsiders, or penalties for side transfers change the feasible redistribution set, so a sum-of-utilities test may no longer be equivalent to the intended coalition notion.

For mixed rational and Byzantine behavior, quantify over disjoint sets \(R,B\), with \(\lvert R\rvert\le k\), \(\lvert B\rvert\le t\). Hold a Byzantine policy \(\tau_B\) fixed and test rational coalition deviations against \((\tau_B,\sigma^*_{-(R\cup B)})\). Separately specify the correctness and utility-loss bounds that honest parties retain despite \(B\). State whether \(B\) and \(R\) share information. This belongs to the family of resilience/immunity concepts reviewed by [Abraham, Alvisi, and Halpern](https://www.cs.utexas.edu/~lorenzo/papers/Abraham11Distributed.pdf); named conventions differ, so the quantifiers should be the authority.

### 5.4 Other properties worth including

| Property | How it fits |
|---|---|
| Sequential rationality | Best-response conditions at information sets together with consistent beliefs. For perfect-information games use subgame perfection; in imperfect-information games subgame perfection alone may leave noncredible threats unaddressed. |
| Approximate IC / exploitability | Bound the supremum unilateral gain. An attack found by search is a lower bound on exploitability; proving small exploitability requires an upper bound on every permitted deviation. |
| Budget balance / no deficit | Include the mechanism/escrow account and prove money conservation or a subsidy bound. Bidder payments need not sum to zero if the seller's account is omitted. |
| Welfare and efficiency | Maximize a social objective subject to correctness and strategic constraints; compare with a feasible optimum or prove an approximation ratio. |
| Strong implementation | Every equilibrium in a specified class satisfies the outcome requirement. Existence of one desirable equilibrium does not establish this. |
| Price of anarchy | Bound the welfare of all equilibria of the chosen kind. |
| Correlated equilibrium | Include the recommendation device, what each player observes, and when it can deviate. Different signal/timing conventions give different notions. |
| Griefing / bounded harm | Bound damage a deviator can impose, perhaps relative to its own cost. Quantify arbitrary attacks if the attacker need not be rational. |
| Sybil / false-name resistance | Add principal-to-identity ownership and identity creation/costs. A theorem for a fixed roster does not cover identity splitting. |
| Robustness to utility misspecification | Quantify over a declared uncertainty set of utility functions; unrestricted preferences would include agents who intrinsically prefer violating the protocol. |
| Fair allocation | Define envy, proportionality, max-min guarantees, or another allocation criterion on terminal outcomes. These are separate from scheduler fairness. |

## 6. Privacy and deniability

Let \(\mathsf{V}_C(P,x,\tau_C,\eta)\) denote the distribution of the complete observable view of coalition \(C\), including its own randomness and retained private information. Fix its own input and all permitted public inputs when varying a protected input \(x\).

For a computation that is supposed to disclose nothing about that input, perfect noninterference can be written

\[
\forall x_0\approx_{pub}x_1,\tau_C,\eta:\quad
\mathsf V_C(P,x_0,\tau_C,\eta)
=\mathsf V_C(P,x_1,\tau_C,\eta).
\]

The same admissible observer and environment policies appear on both sides. If their observations differ during the run, they can react differently. Their choice at a history still cannot depend on unavailable secrets.

Statistical privacy permits total-variation distance at most \(\delta\). Computational privacy restricts observers/distinguishers to an explicit machine class and requires negligible distinguishing advantage as the security parameter grows. Literal equality of ciphertext observations is inappropriate for computationally secure encryption; use a symbolic abstraction with a soundness theorem or computational indistinguishability.

Most mechanisms intentionally reveal something. Auction winners and prices depend on bids, so unconditional noninterference after settlement is usually the wrong requirement. State privacy until a release phase, or use a leakage/ideal-functionality specification that declares exactly what may be learned and when. Simulation-based privacy asks for a simulator that can generate an indistinguishable view using only that permitted information. For interactive protocols the simulator must be causal and obey the release schedule, rather than being given all eventual outputs in advance. [Canetti, *Universally Composable Security*](https://eprint.iacr.org/2000/067) is the relevant stronger compositional framework.

Differential privacy fits as another distributional contract, with a declared neighboring-input relation and

\[
\Pr[\mathsf V_C(x)\in B]
\le e^{\varepsilon}\Pr[\mathsf V_C(x')\in B]+\delta
\]

for every measurable observation event \(B\). Use a separate symbol/namespace for privacy epsilon and incentive epsilon in the implementation.

Deniability must identify the claim being denied and the observer. A weak possibilistic form says that every relevant transcript has an admissible alternative explanation in which the claim is false:

\[
\forall\rho\in\mathcal R_{claim}\;\exists\rho'\in\mathcal R_{\neg claim}:
\operatorname{obs}_J(\rho)=\operatorname{obs}_J(\rho').
\]

Keep the specified public facts fixed in the alternative world. Existence alone gives no probability guarantee: the alternative might be arbitrarily implausible. Stronger cryptographic forms require an efficient simulator or a distributional indistinguishability guarantee, with precise key/state disclosure rules.

Transferable non-repudiation and deniability of the same action to the same observer with the same evidence are competing requirements. They can coexist when the observer or claim differs; the property library should expose that distinction.

## 7. Reusable theorems and proofs

These results demonstrate what a shared proof library can establish. They are sufficient proof rules; failing to find one of these certificates is not a proof that the property fails.

### 7.1 Inductive invariant theorem

Let \(I\subseteq S\). Suppose every initial state is in \(I\), and every transition with positive probability from \(I\), under the behaviors quantified by the contract, returns to \(I\):

\[
s\in I,\quad K(s,a)(s',e)>0\quad\Longrightarrow\quad s'\in I.
\]

Then every execution following positive-probability transitions stays in \(I\); in particular \(\Pr[G I]=1\) for every admitted profile and environment.

**Proof.** Induct on the length of a finite execution prefix. The initial case is the initial-state premise. The step case applies transition preservation to its final step. Every state in an infinite execution occurs at a finite index. For the probabilistic claim, the probability of reaching a bad state at any fixed index is zero; the countable union over indices also has probability zero.

The condition may be restricted to reachable states and action choices admitted at the current history, but proving the stronger condition over all states in \(I\) is often easier to automate. A common invariant can combine asset conservation, nonnegative balances, unique winners, consumed nonces, and irrevocable final decisions. No fairness assumption is needed for these safety facts.

### 7.2 Expected completion from a drift certificate

Let \(T\) be the first time a target is reached. Suppose \(V_t=V(s_{t\wedge T})\) is nonnegative, integrable, and for every admitted strategy/environment and history,

\[
\mathbb E[V_{t+1}\mid\mathcal F_t]
\le V_t-d\,\mathbf1_{\{T>t\}},\qquad d>0.
\]

Then

\[
\mathbb E[T]\le\frac{\mathbb E[V_0]}{d},\qquad\Pr[T<\infty]=1.
\]

**Proof.** Take expectations and sum for \(t=0,\ldots,m-1\). Nonnegativity gives

\[
d\sum_{t=0}^{m-1}\Pr[T>t]\le\mathbb E[V_0].
\]

The sum equals \(\mathbb E[\min(T,m)]\). Monotone convergence as \(m\to\infty\) yields the bound. Positive probability of \(T=\infty\) would make its expectation infinite.

This simultaneously proves almost-sure completion and an expected step bound. Markov's inequality gives the coarse tail bound \(\Pr[T>L]\le\mathbb E[V_0]/(dL)\). Sharper tails require stronger premises.

The drift premise is substantive. If an adversary can stutter forever, it normally fails. For asynchronous protocols one can prove progress over service epochs, then separately prove a bound on the length/cost of each epoch. Weak fairness alone gives no finite expected wall-clock delay.

### 7.3 Best-response certificate for approximate equilibrium

Consider a finite-horizon game with horizon \(H\). Fix the opponents' recommended controllers and a Markov environment. Enlarge the state to include their controller memory and time. Player \(i\)'s deviation problem now has a controlled transition kernel \(P_i(s'\mid s,a_i)\), expected stage reward \(r_i(s,a_i)\), and terminal reward \(g_i(s)\).

Suppose functions \(B_{i,t}\) satisfy

\[
B_{i,H}(s)\ge g_i(s)
\]

and, for every allowed action and each \(t<H\),

\[
B_{i,t}(s)\ge
r_i(s,a_i)+\sum_{s'}P_i(s'\mid s,a_i)B_{i,t+1}(s').
\]

Then every deviation has expected payoff at most \(\mathbb E[B_{i,0}(s_0)]\).

**Proof.** Backward induction. The terminal inequality bounds the remaining payoff at \(H\). If the bound holds at \(t+1\), it bounds the expected continuation payoff of each action at \(t\). The displayed inequality bounds each of those choices, hence any randomized choice conditional on any history. The result follows at time zero.

Therefore, if the accurately computed recommended payoff is \(U_i^*\) and

\[
\mathbb E[B_{i,0}(s_0)]-U_i^*\le\varepsilon
\]

for every \(i\), the profile is an \(\varepsilon\)-Nash equilibrium. For finite rational models and rational certificates, checking these inequalities is an exact arithmetic task. A solver can propose the certificate and Lean can check it.

If the augmented state is hidden from the deviator, optimizing with access to it gives an upper bound for the true partially observed best response. A sufficiently small upper bound still certifies IC. A profitable deviation produced by that stronger model does not establish a real exploit unless it respects the player's information. Tighter certificates require beliefs, information-set reasoning, or a finite-controller deviation model.

The assumptions about fixed opponents and Markov state matter: one must not silently drop opponents' private memory or an adaptive scheduler's state. A theorem against all schedulers can use a stronger bound universally over their allowed choices, though it may become conservative.

### 7.4 Privacy from couplings

Fix two protected inputs and an allowed observer/environment. Suppose the two initial distributions admit a coupling supported on a relation \(R\). Suppose that from every related pair of reachable history states, the next-step distributions admit a coupling that preserves \(R\) and produces identical observer-visible increments. States here may include the memory needed for observation-based strategies.

Then all finite observable prefix distributions are equal. Hence the full observable path distributions are equal in the discrete trace space.

**Proof.** Build coupled finite prefixes inductively. The initial coupling establishes the base. At each step the preservation coupling maintains related states and identical observations. Since the observer has the same view in both copies, its action draws can be coupled identically. The two marginal distributions are the original runs. Induction gives equal observation laws for every finite prefix; cylinder events determine the full path measure.

For a fixed horizon, if the coupling can fail with probability at most \(\delta_0\) initially and at most \(\delta_t\) at each step before failure, a union bound gives observable total-variation distance at most \(\delta_0+\sum_t\delta_t\). Unbounded repetition needs a summable bound or a different argument.

Example: a sender sends \(c=x\mathbin{\oplus}k\) for a uniformly random one-time key. For inputs \(x,x'\), couple keys by \(k'=k\mathbin{\oplus}x\mathbin{\oplus}x'\). Both keys are uniform and both ciphertexts are equal. If the observer sees only this ciphertext and input-independent metadata/timing, the observation distributions are equal. This proof does not hide the message from a recipient who knows the key, and it does not justify reusing the key.

Thus a useful privacy fragment can be implemented by two-run invariants and coupling certificates without first building a complete HyperLTL proof engine.

### 7.5 Incentives preserved by implementation

Let \(P\) be an abstract protocol and \(Q\) its implementation, with recommended profiles \(\sigma_P^*,\sigma_Q^*\). Fix corresponding contexts, types, and environment policies.

Assume that for every concrete unilateral deviation \(\tau_i^Q\), there exists an admissible abstract deviation \(\tau_i^P\) satisfying

\[
U_i^Q(\tau_i^Q,\sigma_{Q,-i}^*)
\le U_i^P(\tau_i^P,\sigma_{P,-i}^*)+\delta_D.
\]

Also assume the honest payoff bound

\[
U_i^Q(\sigma_Q^*)\ge U_i^P(\sigma_P^*)-\delta_H.
\]

If \(\sigma_P^*\) is an \(\varepsilon\)-equilibrium, then \(\sigma_Q^*\) is an \((\varepsilon+\delta_D+\delta_H)\)-equilibrium.

**Proof.** For an arbitrary concrete deviation,

\[
\begin{aligned}
U_i^Q(\tau_i^Q,\sigma_{Q,-i}^*)
&\le U_i^P(\tau_i^P,\sigma_{P,-i}^*)+\delta_D\\
&\le U_i^P(\sigma_P^*)+\varepsilon+\delta_D\\
&\le U_i^Q(\sigma_Q^*)+\varepsilon+\delta_D+\delta_H.
\end{aligned}
\]

For a uniform absolute payoff error \(\delta\), the bound becomes \(\varepsilon+2\delta\). If utility has range width \(M\), a total-variation error \(\alpha\) in the relevant outcome distributions contributes at most \(M\alpha\) to each payoff bound. Explicit implementation cost differences add their own errors. Computational indistinguishability supports corresponding claims for suitably bounded, efficient utility tests; it does not imply arbitrary utility preservation.

The abstract simulator/back-translation must be observation respecting and causal. When environments are quantified, the abstract environment used to compare the baseline and deviation must be compatible with both bounds. Choosing unrelated favorable abstract environments for the two sides would invalidate the proof.

The same inequality argument applies to a declared coalition gain criterion when the refinement covers every corresponding concrete coalition deviation. This is a preservation theorem about implementing a whole strategic context. It does not say that arbitrary compositions of individually incentive-compatible mechanisms are incentive compatible.

### 7.6 An economic enforcement rule

Suppose every deviation in a specified class has expected gross benefit at most \(G\), is detected with probability at least \(p>0\), and detection causes an enforceable loss of deposit \(D\). Assume honest behavior is not penalized and that all other costs and benefits have been included.

Then the expected gain from every such deviation is at most

\[
G-pD.
\]

**Proof.** Expected penalty is at least \(pD\); subtract it from the upper bound on gross gain. Thus \(D\ge G/p\) deters the declared class of deviations. A strict inequality makes all those deviations strictly worse when the stated bounds leave a strict margin.

This theorem connects safety/evidence proofs to mechanism synthesis: the engine can search for a deposit sufficient for a verified detection bound and a declared utility range. It needs guarantees covering every deviation claimed to be deterred. It does not bound an unmodeled external bribe, denial-of-service benefit, detection evasion, or false accusation.

## 8. Worked protocol: a sealed second-price auction

This example combines nontrivial game theory with operational correctness. It deliberately starts with an ideal trusted auction/settlement primitive so that the strategic claim is clear before attempting a distributed implementation.

There are \(n\ge2\) fixed-identity bidders with single-item values \(v_i\ge0\), quasilinear utility, no externalities, no communication/participation costs, and enforceable payments. Bids are nonnegative; use a finite value/bid domain for a finite executable instance, or an unbounded mathematical domain for the parameterized theorem. Tie-breaking uses a fixed priority order independent of reports.

An admission window accepts at most one final sealed report from each bidder; nonparticipation is an explicit outside option. A trusted close event ends the window. Settlement allocates the item to a highest bidder, charges that bidder the highest competing bid (zero if there is no competitor), and pays the seller. If there are no participants it performs a no-sale settlement. Retries with an already-used request identifier have no second effect. Progress relies on an explicit clock/service assumption; safety does not.

The recommended strategy participates and reports \(b_i=v_i\). First analyze the report stage after admission is available, keeping opponents' reports fixed. Let

\[
m_i=\max_{j\ne i}b_j,
\]

where absent opponents are treated as zero for the threshold.

- If \(v_i>m_i\), truthful reporting wins with utility \(v_i-m_i>0\). Any alternative winning report has the same payment; a losing report or abstention gives zero.
- If \(v_i<m_i\), truthful reporting loses with utility zero. A winning deviation pays \(m_i\) and gives negative utility; another losing report or abstention gives zero.
- If \(v_i=m_i\), winning and losing both give zero, including tie-breaking cases.

Therefore truthful reporting weakly dominates every other report and abstention in this reporting game. The argument is pointwise in opponents' bids and so also covers randomized reporting deviations by averaging. The truthful outcome is individually rational. Allocation to a highest-value bidder under truthful reports is efficient for this single-item, no-externality objective.

The same machine admits the following additional proofs:

| Guarantee | Reason |
|---|---|
| At most one winner | The only settlement transition chooses exactly one priority-resolved maximum when there are participants. |
| Money conservation | The winner debit and seller credit are one atomic ledger transition of equal amount. |
| No mechanism deficit | The mechanism never pays out more than the winner payment it receives. |
| Settlement finality | The settled outcome fields are immutable. |
| Idempotence / replay resistance | The settled/session and request-ID guards prevent a second economic effect. |
| Termination by deadline plus service bound | The trusted close/settlement transition executes under the stated bound; this is not implied by the bidding rule alone. |
| Bid privacy before release | The ideal primitive's outward view is independent of hidden bid values before the declared release, aside from explicitly permitted admission metadata. |

This auction is **not** coalition-proof. With values \((10,8,1)\), truthful bids give bidder 1 utility 2 and bidder 2 utility 0. If bidders 1 and 2 submit \((10,0)\), bidder 1 pays 1 and gains utility 9 while bidder 2 remains at 0. The coalition's total utility rises by 7. A side payment of 1 from bidder 1 to bidder 2 makes both strictly better off: their utilities become 8 and 1.

This counterexample illustrates why DSIC does not imply collusion resistance. Without side payments it is already a Pareto-improving coalition deviation; with side payments it improves both coalition members strictly.

There are meaningful limits to the proof. Budget constraints, changing values, auctioneer shill bids, externalities, selective settlement failures, or costly participation change the game. A commit-reveal implementation adds a decision whether to reveal after learning other information. The report-stage proof only transfers to that implementation after establishing a suitable deviation-preserving refinement or directly checking the enlarged game. Privacy after settlement must allow the information revealed by winner and payment.

## 9. Expressiveness and the limits of automation

### 9.1 Relationship to extensive-form games

Any finite extensive-form game with chance and perfect recall embeds in this model. Use finite game-tree nodes as states, encode the player to move in the state, give inactive players only no-effect actions, use chance probabilities for chance nodes, and give the moving player exactly its information set/history as its view. Terminal payoffs become terminal utility. Simultaneous moves can be encoded by joint steps or by hidden intermediate actions.

**Why this preserves the game.** Each original information-set strategy becomes an observation-based controller with the same action probabilities. Conversely, each controller induces the same choices at each original information set. Induction down the finite tree gives the same terminal outcome probabilities, hence the same expected payoffs and deviation comparisons. Terminal stuttering has zero additional payoff. Equivalent constructions work for suitable countable-history games when the relevant measures/utilities exist.

Conversely, unfolding a channel arena into finite histories gives an extensive-form stochastic game whose information classes are induced by the view maps. This can be exponentially or infinitely larger than the original machine representation. It is a semantic interpretation, not the recommended storage format.

This gives a precise reason the foundation supports ordinary mechanism design: familiar direct mechanisms and extensive-form games are already instances. Message queues, local state, and scheduler ownership add the operational detail needed for distributed protocol design.

### 9.2 Tractable fragments

The unrestricted representation is deliberately expressive. Automation comes from recognizable fragments and compositional certificates.

| Fragment | Useful automation | What the certificate does not establish |
|---|---|---|
| Finite-state, fixed finite-memory policies | Exact or certified numerical reachability, expected cost, and Markov-chain analysis. | Robustness to deviations not included in the fixed profile. |
| Finite-state with nondeterministic faults/environment | MDP/game invariants, reachability bounds, and supported temporal objectives. | All games/objectives are not equally easy; fairness and strategy restrictions matter. |
| Finite horizon, finite actions/observations/types | Finite game tree; exact evaluation; best-response analysis of a given profile respecting information sets; finite enumeration is possible in principle. | A horizon-limited guarantee says nothing about behavior after the horizon unless termination/abstraction is proved. |
| Direct mechanisms with finite types/outcomes | Linear incentive constraints for appropriate randomized direct-mechanism formulations; optimization and exact certificate checking. | The revelation/reporting abstraction does not automatically cover distributed implementation attacks. |
| Fixed bound on deviator controller size | Product constructions and verification of the chosen controller class; finite enumeration if controller probabilities also come from a finite set. | Resistance to unrestricted-memory or arbitrary computational deviations. |
| Unbounded data or queues with inductive certificates | Symbolic invariants, rankings, algebraic reasoning, and parameterized proofs. | Complete automatic verification or synthesis. |
| Restricted relational/privacy fragment | Self-composition, product invariants, couplings, and designated simulation rules. | Arbitrary hyperproperties or computational cryptography without additional semantics. |
| Computational cryptographic family | Security reductions under declared assumptions and complexity bounds; composition for appropriate security notions. | Unconditional secrecy against computationally unbounded observers. |

In finite perfect-recall games with opponents fixed, randomized unilateral deviations cannot beat the best deterministic contingent plan: a randomized strategy induces a distribution over such plans, and expected payoff averages their values. This justifies finite enumeration as a completeness argument for that finite fragment; it does not make enumeration efficient.

Finite arena size alone does not make arbitrary strategic reasoning decidable when players have imperfect information and unbounded recall. The undecidability of general imperfect-information Strategy Logic and its decidable hierarchical fragments make this boundary explicit. [Berthon et al., *Strategy Logic with Imperfect Information*](https://arxiv.org/abs/2003.04730).

Similarly, finite local channel machines with unbounded queues need not have a finite global state space. Bounding a queue is a change to the arena unless an invariant proves the bound is never exceeded or a sound abstraction relates the two models. Overflow, dropped messages, and backpressure must have specified behavior. The communicating-machine literature is the relevant starting point: [Brand and Zafiropulo, *On Communicating Finite-State Machines*](https://doi.org/10.1145/322374.322380).

For deadlines and Byzantine progress, some proposed requirements are impossible under their chosen assumptions. Deterministic consensus cannot guarantee agreement, validity, and termination in the standard fully asynchronous message-passing setting allowing even one crash. The correct engine outcome for an impossible contract is a proved incompatibility or an explicit unresolved search, rather than an invented guarantee. [Fischer, Lynch, and Paterson](https://www.cs.princeton.edu/courses/archive/fall07/cos518/papers/flp.pdf).

### 9.3 Lean and external solvers

Use Lean as the authority for theorem statements and proof certificates. A practical module separation is:

| Module | Responsibility |
|---|---|
| `Semantics` | Arena, events, views, strategies, executions, and probability laws. |
| `Channels` | Typed ports, delivery policies, local components, composition, and parser interfaces. |
| `Context` | Types, priors, utilities, costs, corruption, scheduling, and deviation classes. |
| `Properties` | Trace, history, strategic, relational, and resource contracts. |
| `ProofRules` | Invariants, rankings, drift bounds, best-response certificates, couplings, and refinement rules. |
| `Primitives` | Concrete building blocks and the contracts their implementations satisfy. |
| `Finite` | Executable finite representations and certified links to the general semantics. |
| `Synthesis` | Candidate generation, counterexample search, solver adapters, and certificate assembly. |

Start with finite-support discrete steps and finite-prefix executions. Add infinite-path measure semantics when needed for unbounded probabilistic liveness; keep finite and infinite interpretations connected by proved embeddings. Continuous-type mechanisms or continuous-time processes can extend to measurable spaces and kernels without forcing that machinery on the first implementation.

A solver should return a candidate invariant, policy, ranking, rational bound, dual certificate, or other proof object whose soundness is checked in Lean. Exact rational arithmetic is useful for the initial finite fragment. A floating-point result alone is not a formal theorem; turn it into an interval/certificate with justified error or reconstruct an exact proof.

PRISM-games is a plausible back end for supported stochastic-game fragments: its documentation lists turn-based, concurrent, and timed games, with reward and equilibrium properties. Do not export a private-information model to a perfect-information solver and interpret its output as an equivalent game without an abstraction theorem. [PRISM-games](https://www.prismmodelchecker.org/games/).

The grant already identifies Gabriel Santos as a team member and PRISM-games co-developer. That makes this a practical integration path, while the semantic and certificate interfaces should remain independent of any one solver.

## 10. What vertical primitives must preserve

### 10.1 Open composition

A primitive should expose named input/output capabilities, internal state, observations, action ownership, and a transition semantics. Parallel composition combines component states, connects compatible ports through declared channel objects, and hides internal names where appropriate. A shared mutable resource must have an explicit owner/object semantics rather than two components independently updating assumed copies of the same ledger.

For independent simultaneous local steps, the product of the local transition distributions gives the joint distribution. Shared randomness or shared-resource contention must instead appear explicitly in a joint transition or shared object. An interleaving composition includes a scheduler; the scheduler's fairness and visibility are part of the context.

Sequential composition connects the return/output of one component to the next component's initialization, retaining whatever state, observations, resources, and information are actually available afterward. Ignoring those retained facts can create false incentive and privacy composition claims.

Contracts can use assume-guarantee reasoning: a component guarantees an invariant/progress condition when its environment meets a declared interface condition. To compose such contracts, prove the peer components meet those assumptions in the combined system, check scheduling compatibility, and discharge shared-state/resource obligations. Circular assumptions that merely repeat the desired result are not a proof.

### 10.2 Different properties need different preservation theorems

| Property being transported | Required form of preservation |
|---|---|
| State/history safety | A suitable execution or history refinement, preserving labels/abstract state and all admitted attacker behavior. |
| Liveness | Progress-sensitive refinement: no new infinite internal stuttering, compatible fairness, and termination assumptions. |
| Probabilistic behavior | Distribution/scheduler-aware simulation; a set of possible traces is insufficient. |
| Privacy / deniability | View-sensitive relational or simulation guarantee in the stated adversarial contexts. |
| Incentive compatibility / collusion resistance | Every relevant implementation deviation is represented by an admissible abstract deviation, with controlled payoff error. |
| Resource/time guarantees | Explicit mapping or bounds between implementation and abstract costs/clocks. |

For intuition about the strategic requirement, consider two players choosing independent uniform bits, with one rewarded for matching and the other for mismatching. Hidden choices give a matching-pennies equilibrium. If an implementation reveals the first bit before the second player chooses, the second player can always choose its preferred relation. The four possible terminal bit pairs remain the same, and the original uniform policies still generate the same terminal distribution. What changed is the available information for deviations. Equality of honest outputs or of terminal trace sets cannot establish equilibrium preservation.

There is an additional concurrency issue: ordinary linearizability can fail to preserve probability-sensitive behavior when randomized algorithms run under adaptive scheduling. Strong linearizability and other causal refinement notions address this in their applicable settings. This is a reason to require a precise preservation theorem, not a claim that one stronger relation automatically solves all strategic and privacy composition problems. [Golab, Higham, and Woelfel](https://arxiv.org/abs/1103.4690).

A useful primitive package therefore contains:

1. An abstract open arena and interface.
2. A recommended controller where the primitive involves participant choice.
3. An executable implementation and its operational semantics.
4. Explicit substrate, corruption, scheduling, and leakage assumptions.
5. The relevant refinement/coupling/deviation-translation theorem.
6. Resource and approximation bounds, including failure probabilities where relevant.
7. Compositional side conditions and a proof rule for discharging them.

A verified interpreter for the composition language, or a verified compiler with these preservation results, supplies the connection between the composition expression and its execution. Verifying isolated primitive implementations without verifying how they are linked is insufficient. This is the precise additional obligation behind the grant's claim that implementation correctness is inherited by compositions.

## 11. A concrete first Dovetail target

I would initially support fixed finite participant sets; typed private/authenticated channels as declared substrate primitives; explicit rejection, abstention, abort, and timeout; finite-support randomness; finite or provably bounded protocol phases; arbitrary observation-based deviations within that finite horizon; and terminal quasilinear utility with optional step/message costs.

That supports auctions, allocation, escrowed exchange of specified digital rights, voting rules, task routing, and revenue sharing. It does not automatically model real-world delivery of a service: that needs an oracle, adjudication rule, or verifiable task outcome as part of the substrate and the game.

The initial property library should include:

1. Safety invariants and asset conservation.
2. At-most-once effects and finality.
3. Termination/resolution under explicit timing assumptions.
4. Expected and worst-case resource bounds in the chosen fragment.
5. Authentication/correspondence over ideal or verified channel interfaces.
6. Individual rationality with an explicit outside option.
7. Approximate Nash/Bayesian IC and direct-mechanism DSIC.
8. Small-coalition deviation checks with an explicit transfer/information model.
9. No-deficit and welfare constraints.
10. Bounded harm under arbitrary faults.
11. Noninterference for a restricted coupling-friendly fragment, including declared release events.
12. Implementation preservation for the relevant safety, progress, cost, and incentive contracts.

Support simple privacy early: private information is central to mechanism design. Keep full cryptographic deniability, general causal accountability, adaptive-corruption cryptography, unrestricted imperfect-information equilibrium synthesis, and arbitrary unbounded protocol synthesis as separate extensions.

The synthesis objective can be written

\[
\exists P\in\mathsf{DSL}(\mathsf{AllowedPrimitives}),\ \exists\sigma^*:\quad
\mathsf{WellFormed}(P,\sigma^*)\ \land\ \bigwedge_j\Phi_j(P,\sigma^*,\Gamma),
\]

optionally optimizing a declared welfare/cost objective. The allowable primitives and substrate assumptions are fixed by the problem input. The synthesizer cannot satisfy the contract by silently adding a trusted party, omitting a deviation, granting secret visibility, changing utilities, or assuming its own desired progress guarantee.

Return one of three statuses: a protocol with checked certificates; a counterexample or impossibility result with its scope; or an explicitly unresolved search. A failed proof attempt and a found exploit have different evidential force.

The main architectural commitment is one observation-aware operational semantics, with certified restricted representations and multiple proof methods over it. That keeps the channel-machine language close to implementation while retaining the strategic objects required for automated game theory.
