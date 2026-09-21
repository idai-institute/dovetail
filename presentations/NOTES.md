# Speaker notes: Dovetail technical introduction

Target: technically literate protocol designers, no Lean background. Suggested
duration: **28 minutes**, plus questions. Slides 1–5 take 4 minutes; 6–11 take
5 minutes; 12–17 take 6 minutes; 18–27 take 11 minutes; 28 takes 2 minutes.
Slide 29 is a reference appendix. For 25 minutes, shorten the concurrency and
broadcast integration slides and leave the detailed attack arithmetic for questions.

## 1–5: the semantic model

1. **Dovetail.** Explain the target: theoretical protocol design with proofs of
   meaningful properties against explicit attacks. The counts come from the
   recorded repository validation, not a claim of 302 different successful
   guarantees. Counterexamples are certified requirements too.
2. **Object of verification.** A human or agent authors the protocol, statements
   and proofs. Dovetail is the common semantics and checking infrastructure.
   English intentions still need to be compared with the formal propositions.
3. **Arena.** Distinguish the global state from each actor's view. A private type
   could be a valuation or secret input. Views may remember permitted history;
   global history is not automatically available to every actor.
4. **One round.** Read `bind` as “sample, then continue.” Ordinary participant
   actions are independent conditional on the pre-round history. The environment
   is sampled first internally, but its fresh action is not passed to players in
   that round. Shared signals and pooled coalition controllers model correlation.
5. **Coalitions.** An arbitrary-memory attacker can remember everything it has
   learned and coordinate members' actions. This matters for both privacy and
   incentives; proving a result for memoryless deviations can miss real attacks.

Sources: [Core](../Dovetail/Core.lean), [Controllers](../Dovetail/Controllers.lean),
[formalization guide](../docs/FORMALIZATION.md).

## 6–11: describing a protocol in the DSL

6. **Levels.** A client program is an interaction tree; a process is a repeated
   participant activation; concurrent code adds task and channel operations;
   asynchronous traces make delivery and processing explicit. These are distinct
   APIs with specific bridges.
7. **Typed interface.** Read the Lean declarations informally. A `claim` returns
   a Boolean; `remaining` returns a natural number. The service stores a counter.
   At zero it rejects a claim, regardless of what the client wants.
8. **Interpreter.** Walk through the call equation: invoke, retain the new state,
   then choose the continuation using the reply. The full output contains both
   state and client result. Privacy needs an explicit projection.
9. **Checked example.** The client uses two claims and queries the counter. The
   displayed theorem proves its exact distribution. The separate induction
   theorem covers every client of this result type and every initial counter,
   including finite random choices. The code is imported into the slide from
   [Quota.lean](../docs/examples/Quota.lean), so it is not pseudocode.
10. **Composition.** Linking means replacing calls with lower-level programs.
    `run_link` proves equality of state/result laws, not just matching return
    values on one test. Process compilation has its own exact execution theorem.
11. **Concurrency.** Highlight actual authorization checks. Dynamic task creation
    is not dynamic economic membership. A live unfinished child blocks `join`;
    an empty channel read instead returns `none`. Those distinctions affect progress.

Sources: [Language](../Dovetail/Protocol/Language.lean),
[Process](../Dovetail/Protocol/Process.lean),
[Concurrent](../Dovetail/Protocol/Concurrent.lean),
[Async execution](../Dovetail/Protocol/Async/Execution.lean),
[DSL guide](../docs/DSL_REFERENCE.md).

## 12–17: reading the properties mathematically

12. **Safety and agreement.** Explain the two time variables in agreement.
    Decisions made at different times must match. A protocol that never decides
    can satisfy agreement, hence the separate progress properties.
13. **Liveness.** `LeadsTo` includes a trigger at every time. Bounded response
    adds a deadline. Weak fairness is “eventually always enabled implies
    infinitely often taken”; strong fairness weakens the enabling premise to
    infinitely often. Concrete asynchronous models instantiate more specific
    event fairness conditions.
14. **Privacy.** Perfect privacy equates laws for publicly equivalent inputs.
    DP bounds probabilities for every event and adjacent input pair. Reverse
    inequalities require symmetric adjacency. The private-selection example uses
    whole-record replacement with a fixed database size, not add/remove adjacency.
15. **Incentives.** Nash fixes the other strategies; dominant truthfulness works
    against every other report profile. Operational private-memory guarantees
    additionally need a bridge from all actual attacks to the mechanism.
16. **Coalition hierarchy.** A coalition can weakly help everyone while strictly
    helping only one. A no-all-strict-gain result would permit that attack. The
    transferable notion concerns aggregate utility and hence possible internal
    compensation. Always specify whether values are fixed or averaged over types.
17. **Certificate.** The certificate is a proof of every listed proposition.
    Named assumption packages contain ordinary predicates, not newly trusted Lean
    axioms. Policy permission does not supply evidence. Seven manifests use typed
    package policies; legacy manifests still receive logical dependency audits.

Sources: [property reference](../docs/PROPERTY_REFERENCE.md),
[Trace](../Dovetail/Properties/Trace.lean), [Privacy](../Dovetail/Properties/Privacy.lean),
[GameTheory](../Dovetail/GameTheory.lean), [assumption guide](../docs/ASSUMPTIONS.md).

## 18–21: distributed and mechanism-design results

18. **Broadcast.** The three thresholds do different jobs: enough ECHOs establish
    an initial READY; f+1 READYs relay it; 2f+1 READYs permit delivery. Honest
    single-send restrictions and authenticated identities are part of the model.
    Under 3f<n, agreement needs no fairness. Honest-source delivery requires a
    valid source input; it and totality need fair delivery and processing.
    A malicious silent source is allowed.
19. **Integration.** The proof stack includes actual participant handlers,
    session routing and durable recovery. The communication bound counts logical
    transmissions including loopback, not retries, bytes or Byzantine traffic.
    Static membership/faults and the network/processor conformance contracts remain
    substantive assumptions. This is reliable broadcast, not total-order consensus.
20. **VCG allocation.** Allocation maximizes reported total value over a fixed
    public menu. The payment is the value others could achieve without i minus
    what they achieve in the chosen outcome. Own true utility therefore aligns
    with total true-plus-other-reported value, giving DSIC. Nonnegative values
    establish IR; pivot payments are nonnegative. The full resource menu yields
    global feasible welfare optimality. The executable optimizer is exponential.
21. **Collusion.** Compute the truthful payment: without job 1, job 0 can achieve
    value 10; in the split, the other winner contributes 6, so payment is 4. If
    both single-resource jobs report 20, the other winner's reported contribution
    cancels its counterfactual contribution, making each payment zero. This is a
    proved coalition failure despite unilateral truthfulness.

Sources: [broadcast guide](../docs/RELIABLE_BROADCAST.md),
[broadcast guarantees](../Dovetail/Consensus/ReliableBroadcast/Guarantees.lean),
[VCG](../Dovetail/Mechanisms/Combinatorial/VCG.lean),
[allocation scenarios](../Dovetail/Mechanisms/Combinatorial/Scenarios.lean).

## 22–23: privacy through an adaptive API

22. **Selection.** Each candidate's score changes by at most one under a record
    replacement. Integer weights implement an exponential law with base p/q,
    without trusting floating-point rounding. Normalization contributes the second
    factor to epsilon=2 ln(p/q). The accuracy inequality compares a sampled score
    to any fixed reference candidate; it is empirical, not population accuracy.
    At p=q the law is uniform and epsilon=0; the accuracy bound is then weak.
23. **Adaptive clients.** A client can choose its next query based on all prior
    replies and its random choices. The service enforces the budget. The theorem
    includes the entire public service state and arbitrary return value, while the
    database is a private closure parameter. The same client program is compared
    on both neighboring inputs; it has no separate database oracle. The ticket
    total counterexample shows why the exact observer boundary matters. New service
    instances reset budgets unless a larger system enforces shared accounting.

Sources: [private-selection guide](../docs/PRIVATE_SELECTION.md),
[rational sampler](../Dovetail/Privacy/PrivateSelection/Rational.lean),
[generic adaptive service theorem](../Dovetail/Protocol/PrivateService.lean).

## 24–27: a positive coalition-resistance result

24. **Infrastructure.** Resource needs and nonnegative costs are public. A
    participant's private value is for receiving its entire excludable bundle.
    Each resource cost is split equally among its served users. Removing users
    raises remaining shares; this cross-monotonicity drives the elimination rule.
    Reports equal to a charge stay admitted. Rational values are supported by the
    symbolic theory; the actual sealed example uses bounded natural reports.
25. **Trace.** Organization 3 cannot pay its initial share of 2. Remove it and
    recompute: organization 0 pays 3, organization 1 pays 3+3, organization 2 pays 3.
    Stopping after only one pass can be wrong in other examples; there is a checked
    counterexample where premature settlement destroys participation incentives.
26. **Random coalitions.** Do not infer the expected theorem just by mixing a
    deterministic result: lotteries can compensate different losers across outcomes.
    The proof forms the union of all served sets with positive probability. If every
    colluder weakly gains in expectation, the union must be affordable at true values.
    It is therefore contained in the greatest truthful affordable set; cross-monotonicity
    bounds each utility, giving equality. Actual controller laws satisfy the needed
    admission/payoff bridge. This fixes values before averaging attack randomness.
27. **Transfers and limits.** If all colluders were truthful beneficiaries, a
    stronger result prevents each member's gain even when accomplices accept losses.
    Summing and adding balanced internal transfers proves the displayed bound.
    Independently, a served coalition cannot beat its aggregate utility by self-funding.
    The restriction to beneficiaries matters: a proved bribe recruits someone who
    would otherwise be unserved. Ex-ante type insurance is another checked boundary.

Sources: [shared-infrastructure guide](../docs/SHARED_INFRASTRUCTURE.md),
[expected coalition proof](../Dovetail/Mechanisms/CostSharing/Coalitions.lean),
[operational and transfer results](../Dovetail/Mechanisms/CostSharing/Protocol.lean),
[resource funding](../Dovetail/Mechanisms/CostSharing/Resources.lean).

## 28–29: use the repository

28. **Start.** Run the small tutorial, select a nearby example, inspect its exact
    model and requirements, then modify the protocol and prove the new statements.
    Readiness is for theoretical design and proof work. Physical conformance and
    optimized implementations remain distinct projects. The existing 7,850-declaration
    audit predates the separate documentation tutorial.
29. **Appendix.** Leave the source map available during questions. The complete
    catalog includes the sealed auction and all smaller examples omitted from this
    short talk. It distinguishes checked properties, assumptions and failure witnesses.

Sources: [documentation hub](../docs/README.md),
[complete catalog](../docs/PROTOCOL_CATALOG.md),
[validation evidence](../VALIDATION.md), [readiness](../docs/READINESS.md).
