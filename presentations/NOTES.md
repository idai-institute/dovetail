# Speaker notes: formalization, DSL and a worked proof

Audience: technically literate protocol designers without assumed Lean knowledge.
The deck is descriptive: explain the objects, definitions and proof obligations,
then trace one example through the actual implementation. Avoid treating theorem
counts or tool availability as evidence of model fidelity.

Suggested timing: **28 minutes**. Slides 1–6: 5 minutes. Slides 7–13: 6 minutes.
Slides 14–20: 9 minutes. Slides 21–23: 3 minutes. Slides 24–28: 5 minutes.
Slide 29 is an appendix for reference. For 25 minutes, shorten the existing-example
survey; keep the worked proof intact.

## 1–6: objects and notation

1. **Introduction.** Describe Dovetail as a Lean library. The author supplies the
   model, statements and proofs; the system supplies semantics and checking.
   The transfer example occupies the middle of the talk.
2. **Components.** Distinguish the protocol from the property of that protocol.
   Both can be written in Lean, but a definition of a transition is not evidence
   of its safety. The properties use Lean `Prop`, not another standalone DSL.
3. **Types and values.** Capital letters generally name types or sets, lower-case
   symbols their elements. N is the finite identity set, S the global state type.
   Θᵢ and θᵢ are a private-input type and a particular private input. A profile is
   a tuple indexed by participants. The observation functions expose only the
   information assigned to that actor. Here Vᵢ names the view type, not utility.
4. **Probability.** PMF means a discrete probability distribution. Point mass
   p(x) differs from the probability of an event B, which sums masses over B.
   Support contains outcomes with positive mass. `pure` is deterministic, `map`
   transforms a sampled value, and `bind` samples a second law selected by the
   first result. Lean uses extended nonnegative reals internally. The same δ
   letter later denotes DP slack; δₓ here is the customary point-mass notation.
5. **Arena execution.** σᵢ and η are observation-based policies. K is the physical
   or abstract substrate's transition law; z is a finite event list. Rₜ is a law
   on complete histories after t rounds, not a law on just current states.
   The environment's freshly sampled action is not passed to players before they
   act. Correlation requires a modeled signal or pooled coalition controller.
6. **DSL APIs.** The worked proof only needs `Service` and `Program`. Local processes,
   concurrent tasks and asynchronous traces are additional APIs, not implicit
   features of the payment model. A service theorem is a valid protocol result
   without introducing economic players, utilities or an arbitrary arena wrapper.

Sources: [Core](../Dovetail/Core.lean), [Controllers](../Dovetail/Controllers.lean),
[Language](../Dovetail/Protocol/Language.lean), [DSL reference](../docs/reference/DSL_REFERENCE.md).

## 7–13: the transfer protocol, in mathematics and code

The complete source is [RetryPayment.lean](../docs/examples/RetryPayment.lean);
the longer explanation is [the walkthrough](../docs/guides/RETRY_PAYMENT_WALKTHROUGH.md).

7. **Problem.** State the scope before the result: a trusted atomic two-account
   ledger. The balances are natural numbers, and H records successful keys. There
   is one fixed payer/payee pair, not a general authenticated banking system.
8. **Transition.** Read each component of the successful state triple: debit,
   credit, record key. Otherwise retain the entire state. The Boolean means “a
   new transfer occurred.” A duplicate returning false may follow an earlier true
   reply; do not interpret false as “the payment never happened.” Keys are scoped
   to this one modeled ledger. The model allows key collisions and rejects reuse
   after success; it does not prove a key-generation protocol avoids collisions.
9. **Types.** Explain `structure`, fields and `inductive` request constructors.
   `Reply : Request → Type` is request-dependent: a payment returns Bool and a
   query returns a pair. This is why continuations can use a correctly typed reply.
10. **Transition code.** `⟨...⟩` constructs a state record and `(s, false)` constructs
    a pair. The guard a≤bₚ matters because natural subtraction saturates at zero.
    On success the key is inserted even when the amount is zero. Insufficient
    funds does not insert a key. The code is a direct case split of the formula.
11. **Service.** `handle` dispatches requests and returns the matching reply type.
    The service sets the initial law and wraps each deterministic result with
    `PMF.pure`. `abbrev` exposes the concrete state type to Lean's elaborator; it
    has no additional runtime meaning. The `noncomputable section` in the file
    permits the semantic probability API; the transition itself is deterministic.
12. **Client and trace.** `.call` is the program constructor; `fun _ =>` ignores
    the Boolean reply and continues. The same key is submitted twice. Walk through
    balances 10/0 → 7/3 → 7/3. The balance query returns 7/3. `Prod.snd` selects
    the client result from the retained final state and result. The theorem proves
    this exact law; it is not yet the proof for arbitrary clients. There is no
    modeled transport loss: deliberately repeating a call is the retry workload.
13. **Evaluation.** Define all symbols before reading the equations: X is the
    return type; k is a continuation; c a request; r its reply; q the sampling law.
    For calls, service state is passed to the handler and the resulting state to
    the continuation. State is retained, rather than reset between operations.
    For random sampling, the sampled value selects a continuation but sampling
    itself does not change service state.

## 14–20: specification and complete proof

14. **Property statement.** `Conserves p` is a proposition for a particular program,
    while the theorem will prove it for every p and return type X. Spell out each
    quantifier: funding parameter, starting state, possible final state/result.
    The starting state in `eval` need not be the initial state; this stronger
    formulation is useful for induction. The funding parameter affects only the
    initial law, so the transfer evaluator from a given state is independent of it.
    `out.1` and `out.2` are first and second pair projections. This is a per-outcome
    property, which is stronger than expected total conservation.
15. **One-call proof.** There are three semantic cases: duplicate, sufficient funds,
    and insufficient funds. The two rejection cases leave the total unchanged by
    simplification. In the successful case, `omega` uses the sufficient-funds
    hypothesis to justify subtraction and conservation. It constructs checked
    arithmetic evidence; it is not an axiom that the handler is safe. `handle_conserves`
    adds the balance query, where equality is definitional (`rfl`).
16. **Induction idea.** The induction hypothesis covers every starting state for
    each continuation. The call case has an intermediate state m: the handler
    proves total(m)=total(s), the continuation proves total(s′)=total(m), and
    transitivity proves the target. The random case selects a supported branch;
    no expected-value argument or assumption about honest choices is required.
17. **Read the complete Lean proof.** `intro funds` fixes an arbitrary funding.
    `induction p` creates the three syntax cases. For pure, the support of a point
    mass forces out=(s,x). In the call case, `simp` unfolds the deterministic
    invocation and turns the original support hypothesis into one for the
    continuation. `tail.trans` composes equalities. For sample, the support-of-bind
    lemma gives z and evidence hz that the final result occurs in that branch.
    These lines are the entire theorem body, not a proof sketch with omitted cases.
18. **Run corollary.** Specialize the arbitrary starting state to (F,0,∅). Its total
    is F. Unfolding `run` and the pure initial law reduces to the previous theorem.
    The quantification includes every terminating adaptive randomized client in
    this API, not just the displayed two-payment program. It does not include
    direct memory writes that are absent from the API.
19. **Duplicate property.** `replay_ignored` includes a recorded-key hypothesis
    and proves the whole state/reply pair. `transfer_idempotent` proves equality
    only of states: the Boolean reply can differ on repetition. For a successful
    first request, the key insertion makes the repeated request a duplicate.
    Rejections repeat unchanged. The file also proves `handle_remembers` and lifts
    it through arbitrary programs; `delayed_replay_ignored` uses this to cover
    intervening calls and a different requested amount after the key is recorded.
20. **Scope.** List what was quantified and what was assumed by the model. Anyone
    represented by this client interface can attempt to spend the payer's balance;
    no authorization claim follows. Atomicity is how `invoke` is modeled, not a
    theorem about non-atomic storage. The check command verifies the source and
    prints the displayed/top-level proofs' logical dependencies. It is separate
    from the production certificate catalog.

For questions, the complete source also contains proofs that successful request
keys are never forgotten. No new logical axiom or unfinished proof supplies either
conservation or duplicate suppression.

## 21–23: other mathematical property definitions

21. **Trace properties.** Here H is the honest identity set, not the example's key
    set; define it afresh. ρ(t) is state at time t and ℛ the permitted trace family.
    Agreement quantifies across different times, not just simultaneous decisions.
    Response quantifies over every triggering time. Fairness restricts allowed
    traces; it does not alone impose a numerical deadline.
22. **Privacy.** L maps private inputs to observed laws. B is an event, which can be
    any set of discrete outputs. Perfect privacy's relation means same permitted
    public information; DP's adjacency relation means a protected neighboring
    input change. ε is nonnegative real and δ extended nonnegative real in the
    implementation. Swapping inputs gives the reverse DP inequality only for
    symmetric adjacency. Specify transcript and memory coverage explicitly.
23. **Incentives.** A profile is a tuple of strategies, and a unilateral deviation
    replaces one entry. ε-Nash bounds every such gain. For a coalition, no Pareto
    gain excludes all members weakly gaining and at least one strictly gaining.
    It is stronger than excluding only all-strict gains, but differs from bounding
    aggregate transferable utility. Fix whether utilities average only attack
    randomness or also average over private types before stating the guarantee.

Sources: [Temporal](../Dovetail/Temporal.lean), [Trace properties](../Dovetail/Properties/Trace.lean),
[Privacy properties](../Dovetail/Properties/Privacy.lean), [GameTheory](../Dovetail/GameTheory.lean).

## 24–28: existing protocol results and certificate checking

24. **Broadcast.** Define n, f and the source before listing thresholds. Honest
    parties send at most one ECHO and READY value under the modeled rules. Safety
    holds for arbitrary scheduling under the authenticated static-fault model.
    Honest-source delivery additionally requires a valid input; it and totality
    require delivery/processing fairness. A malicious source can stay silent.
25. **Allocation.** Define allocation set, true values and reported values before
    using the optimizer. The report-independent tie ordering and menu are part of
    the mechanism. The first payment term is others' counterfactual optimum; the
    second is their value in the chosen allocation. DSIC works against all other
    reports. The operational private-memory bridge is stated against truthful
    outsiders in the sealed service. IR requires nonnegative values. Neither DSIC
    nor exact welfare optimization implies coalition resistance.
26. **Selection.** A is now a finite nonempty candidate set and D a fixed-size
    database. Score sensitivity is at most one under whole-record replacement.
    For rational β=p/q≥1, multiplying weights by qᴺ yields the exact integer
    sampler used by the implementation. B tokens bound the total pure-DP cost.
    The adaptive theorem includes the entire specified public transcript and
    client result; private database access outside the API would change the model.
27. **Funding.** Nᵣ is the public set of users needing resource r. For served i
    needing r, the denominator is nonzero because i belongs to S∩Nᵣ. Recompute
    shares after eliminating participants. The generic coalition theorem fixes
    values before taking expectations over arbitrary attack randomness. The
    stronger internal-transfer result restricts all colluders to truthful
    beneficiaries. Bribing an unserved recruit and ex-ante insurance are proved
    boundaries, not unresolved proof holes.
28. **Certificates.** A certificate proves every named proposition in a bundle.
    The exact statement matters: the requirement type permits arbitrary Lean
    propositions, so semantic review must check their relationship to the model.
    Model premises are predicates and logical axioms are trusted foundations;
    the two audits have different roles. The teaching example is checked directly
    without adding an unrelated arena simply to obtain a manifest.
29. **Reference appendix.** Leave the code path and check commands visible during
    questions. The source includes every displayed theorem and the delayed-replay
    bridge. The module index and catalog lead to larger developments.

Sources: [broadcast](../docs/guides/RELIABLE_BROADCAST.md),
[allocation](../docs/guides/COMBINATORIAL_AUCTION.md),
[private selection](../docs/guides/PRIVATE_SELECTION.md),
[funding](../docs/guides/SHARED_INFRASTRUCTURE.md),
[assumptions](../docs/reference/ASSUMPTIONS.md), [certificate API](../Dovetail/Protocol/Verification.lean).
