#import "illustrated-theme.typ": *
#show: setup

#chapter("cover", "Introduction + worked examples + reference", text(size: 34pt)[Dovetail\ an illustrated guide], sources: ("README.md", "docs/examples/RetryPayment.lean"))[
  #text(size: 18pt, fill: teal)[From a repeated payment to a precise proof]

  A payment succeeds. Its reply is lost. The client tries again. Does money move twice? Start with this small question, then follow the same method through distributed protocols, private computation, and economic mechanisms.

  #fig(225, [The running example: one successful key, one transfer, two calls.])[
    #node(5, 20, 130, 63, [Client], detail: [pay key 7, amount 3])
    #node(220, 20, 275, 63, [Atomic ledger], detail: [payer 10 → 7 · payee 0 → 3], kind: "state")
    #edge(135, 50, 220, 50)
    #tag(141, 28, 72, [request])
    #edge(220, 101, 135, 101, color: amber, dashed: true)
    #tag(142, 110, 73, [reply lost], color: amber)
    #node(5, 151, 130, 63, [Client retries], detail: [same key 7])
    #node(220, 151, 275, 63, [Key 7 is already recorded], detail: [balances stay 7 and 3], kind: "state")
    #edge(135, 183, 220, 183)
    #tag(139, 158, 78, [retry])
    #edge(355, 83, 355, 151)
    #tag(364, 110, 130, [remember success])
  ]

  Dovetail is a Lean library for defining mathematical protocol executions and proving properties of them. The author supplies the model, the protocol, the claims, and their proofs. Dovetail supplies semantics, reusable results, and certificate checking.

  #two([
    == Read from the beginning
    The introduction assumes programming and state-machine familiarity, with no Lean background. Each diagram is followed by its meaning and the scope of the claim.
  ], [
    == Return as a reference
    The final section collects the twenty properties, ten assumptions, ten primitives, notation, APIs, and proof patterns from the example-led approach.
  ])

  #note[*Three questions recur.* What should hold? What operations build it? What conditions make the argument valid? These are the *property*, *primitive*, and *assumption*.]
]

#chapter("route", "How to use this guide", "A route through the pictures", sources: ("docs/README.md",))[
  Read the payment sequence first. Then follow a question into the models, properties, or case studies. Page numbers and source names are clickable; PDF bookmarks provide another route.

  #fig(145, [The same reasoning connects the introduction to the reference.])[
    #node(0, 12, 145, 58, [Specify], detail: [state · views · adversary])
    #node(180, 12, 145, 58, [Execute], detail: [calls · steps · laws])
    #node(360, 12, 145, 58, [Prove], detail: [property + premises])
    #edge(145, 41, 180, 41) #edge(325, 41, 360, 41)
    #node(180, 100, 145, 40, [Review the boundary], kind: "boundary")
    #edge(430, 70, 325, 120, color: amber)
    #edge(180, 120, 70, 70, color: amber)
  ]

  #two([
    == Introduction and models
    #indexline("purpose", "What Dovetail checks")
    #indexline("machine", "A guarded state machine")
    #indexline("payment", "The retrying-payment execution")
    #indexline("conservation", "An invariant proof in pictures")
    #indexline("replay", "Keys survive intervening calls")
    #indexline("program", "Typed calls and continuations")
    #indexline("probability", "Probability and observations")
    #indexline("arena", "A round with many participants")
    #indexline("process", "Private memory and activation")
    #indexline("schedule", "Scheduling and fairness")
    #indexline("concurrent", "Tasks, channels, and ownership")
    #indexline("refinement", "Linking and refinement")
    == Properties
    #indexline("temporal", "Safety, progress, and finality")
    #indexline("auth", "Authentication and atomicity")
    #indexline("agreement", "Agreement under faults")
    #indexline("privacy", "Privacy as a law of observations")
    #indexline("incentive", "Incentives and participation")
    #indexline("coalition", "Three coalition targets")
    #indexline("cost", "Evidence and resource bounds")
  ], [
    == Worked studies
    #indexline("auction", "Allocate bundles and charge impact")
    #indexline("sharing", "Fund shared infrastructure")
    #indexline("survey", "Release privately within a budget")
    #indexline("broadcast", "Broadcast through ECHO and READY")
    #indexline("budgeting", "Represent groups in public budgets")
    #indexline("atlas", "Bitcoin, stablecoins, and more")
    == Premises and reference
    #indexline("assurance", "Separate models from platforms")
    #indexline("assumptions-a", "Assumptions A01–A05")
    #indexline("assumptions-b", "Assumptions A06–A10")
    #indexline("primitives-a", "Primitives R01–R05")
    #indexline("primitives-b", "Primitives R06–R10")
    #indexline("author", "Build and check a development")
    #indexline("certificate", "Read a certificate")
    #indexline("properties-a", "Properties P01–P10")
    #indexline("properties-b", "Properties P11–P20")
    #indexline("notation", "Notation and vocabulary")
    #indexline("api", "DSL and semantics map")
    #indexline("recipes", "Proof patterns and counterexamples")
    #indexline("sources", "Source map and further reading")
  ])
  #small[*Diagram key:* teal = operations or claims; blue = states or retained data; amber = a boundary or failure. Labels carry the meaning as well as color. Arrows mean the relation named beside them.]
]

#chapter("purpose", "Introduction / 01", "A protocol, a claim, and a proof", sources: ("Dovetail/Protocol/Verification.lean", "docs/reference/PROTOCOL_PIPELINE.md"))[
  “Retries are safe” is a design intention. To make it checkable, define the allowed requests, how the ledger changes, and what “safe” means for every execution covered by the claim.
  #fig(218, [The author constructs the left-hand artifacts. Lean checks their formal relationship.])[
    #node(0, 5, 152, 65, [Model], detail: [state + transitions\ observations + faults], kind: "state")
    #node(0, 94, 152, 65, [Protocol], detail: [recommended participant\ programs])
    #node(194, 49, 135, 65, [Execution law], detail: [possible histories\ and their probabilities])
    #edge(152, 36, 194, 72) #edge(152, 125, 194, 92)
    #node(370, 49, 135, 65, [Property], detail: [a precise Lean\ proposition])
    #edge(329, 81, 370, 81)
    #node(194, 165, 311, 46, [Proof checked by Lean], detail: [named claims + audited logical dependencies])
    #edge(437, 114, 437, 165)
  ]
  == Describe everything the adversary can do
  Honest client code may send each payment once. The service must still handle repeated, malformed, or otherwise permitted hostile requests. A theorem over arbitrary clients is stronger than a calculation of the recommended client’s run.

  == Keep three artifacts separate
  A *definition* says what conservation means. A *proof rule* says that initial truth and step preservation imply an invariant. A *protocol theorem* supplies those premises for a particular handler. Having the first two does not establish the third.

  #note[*Running requirement.* For every terminating adaptive client and every possible final outcome, the two balances add up to the initial funds. A separate requirement says that successful request keys cannot take effect again.]

  #boundary[*Scope.* A checked theorem describes the mathematical executions in its statement. Connecting a filesystem, network, processor, or payment rail to those executions requires a realization argument or explicit external premises.]
]

#chapter("machine", "Introduction / 02", "Start with a guarded state machine", sources: ("docs/examples/RetryPayment.lean",))[
  The ledger state is $s=(b_p,b_q,H)$: payer balance, payee balance, and the set of successful keys. Balances and request amounts are natural numbers. A request supplies a key $k$ and amount $a$.
  #fig(253, [Every request reaches a defined branch. Invalid or duplicate requests leave the state unchanged.])[
    #node(171, 0, 163, 46, [pay(k, a)])
    #node(171, 77, 163, 48, [Is k already in H?])
    #edge(252, 46, 252, 77)
    #node(0, 77, 125, 73, [Reject], detail: [same state\ reply false], kind: "boundary")
    #edge(171, 101, 125, 101, color: amber) #tag(124, 77, 48, [yes])
    #node(171, 165, 163, 48, [Is a ≤ payer balance?])
    #edge(252, 125, 252, 165) #tag(262, 137, 43, [no])
    #edge(171, 188, 91, 150, color: amber) #tag(98, 158, 45, [no])
    #node(378, 151, 127, 91, [Transfer], detail: [debit a · credit a\ record k\ reply true], kind: "state")
    #edge(334, 188, 378, 188) #tag(334, 162, 43, [yes])
  ]
  $ (b_p,b_q,H) -> (b_p-a,b_q+a,H union {k}) $
  This update occurs only when $k in.not H$ and $a<=b_p$. A balance query returns $(b_p,b_q)$ without changing anything. The Boolean payment reply means “this call made a new transfer.”

  == Atomic means one modeled step
  Debit, credit, and recording the key belong to the same transition. There is no intermediate state with only the debit applied. Implementing these as separate physical writes would require a different model or a proof that the implementation behaves atomically.

  #boundary[*Keys carry meaning.* This tutorial has two fixed accounts and uses the key alone for deduplication. Reusing a successful key with a different amount is still rejected. A real multi-user design must specify ownership, session scope, and payload binding.]
]

#chapter("payment", "Introduction / 03", "Walk through the repeated payment", sources: ("docs/examples/RetryPayment.lean", "docs/guides/RETRY_PAYMENT_WALKTHROUGH.md"))[
  Initialize the ledger with ten units. The client calls `pay(7,3)`, repeats that call, and then asks for the balances. The server remembers successful requests even if the client ignores a reply.
  #fig(294, [A sequence diagram: time runs downward; arrows are calls and replies.])[
    #node(0, 0, 105, 36, [Client])
    #node(265, 0, 235, 36, [Ledger: (10, 0, ∅)], kind: "state")
    #edge(53, 44, 53, 286, arrow: false, color: rule)
    #edge(382, 44, 382, 286, arrow: false, color: rule)
    #edge(53, 67, 382, 67) #tag(109, 45, 195, [pay(7, 3)])
    #node(315, 76, 135, 35, [(7, 3, {7})], kind: "state")
    #edge(382, 129, 53, 129, color: amber, dashed: true)
    #tag(98, 107, 210, [true · reply may be lost], color: amber)
    #edge(53, 169, 382, 169) #tag(108, 147, 195, [pay(7, 3) again])
    #node(315, 178, 135, 35, [(7, 3, {7})], kind: "state")
    #edge(382, 231, 53, 231) #tag(100, 210, 205, [false · no new transfer])
    #edge(53, 255, 382, 255) #tag(129, 235, 170, [balances])
    #edge(382, 282, 53, 282) #tag(121, 261, 188, [(7, 3)])
  ]
  == What the checked example establishes
  The theorem `retry_balances` says the client’s returned balance pair has the deterministic law $delta_((7,3))$. It is an exact interpreter calculation, with the two payment replies intentionally ignored.

  == What the picture adds as motivation
  Lost network replies motivate retries, but the tutorial’s service interpreter has no network or crash transition. Its checked code issues two calls directly. The broader claim comes from proving conservation and remembered keys for *every* client, on the next two pages.

  #note[*At most once is about effects.* The ledger can receive many calls and return many replies. Only the first eligible call with a fresh key can create a transfer. This does not promise that an eligible call will eventually be processed.]
]

#chapter("conservation", "Introduction / 04 · P01 / P06", "Turn a local equation into a proof", sources: ("docs/examples/RetryPayment.lean", "Dovetail/Protocol/Invariant.lean"))[
  Define the invariant $I(s): b_p+b_q=F$, where $F$ is the initial total. Prove it first for one service operation, then lift it through every branch of a client program.
  #fig(235, [A proof structure, not a sampled execution: every constructor is covered.])[
    #node(0, 0, 150, 69, [Return], detail: [no state change\ total stays F])
    #node(178, 0, 150, 69, [Call], detail: [handler preserves F\ continuation preserves F])
    #node(355, 0, 150, 69, [Sample], detail: [each possible branch\ preserves F])
    #edge(75, 69, 193, 117) #edge(253, 69, 253, 117) #edge(430, 69, 314, 117)
    #node(133, 117, 240, 49, [Every supported final state], detail: [has the same total as its starting state])
    #edge(253, 166, 253, 191)
    #node(133, 191, 240, 41, [Initialize at (F, 0, ∅) → total F], kind: "state")
  ]
  == Check the successful branch
  The balance guard supplies $a<=b_p$. Therefore subtraction is legitimate in the natural numbers, and
  $ (b_p-a)+(b_q+a)=b_p+b_q. $
  Rejection and balance queries leave the state unchanged. These cases establish `handle_conserves`.

  == Induct over the interaction tree
  A return changes no state. A call performs a preserving operation and then a continuation to which the induction hypothesis applies. Sampling mixes preserving continuations, so every outcome with nonzero mass still satisfies the invariant.

  #note[*Exact scope.* `every_client_conserves` covers every adaptive randomized terminating `Program`. `run_conserves` starts it from the initial state. The production theorem `Program.run_invariant` provides the reusable initialization/preservation rule for arbitrary services.]
]

#chapter("replay", "Introduction / 05 · P07", "Remember the key through other calls", sources: ("docs/examples/RetryPayment.lean",))[
  Adjacent duplicate suppression is a start. A retry can arrive after many unrelated operations. The useful invariant is that the successful-key set never shrinks: $H subset.eq H'$ at every service call.
  #fig(196, [Membership of key 7 survives all intervening client operations.])[
    #node(0, 18, 138, 66, [Success: key 7], detail: [H = {7}], kind: "state")
    #node(183, 18, 138, 66, [Other operations], detail: [H includes {7}], kind: "state")
    #node(367, 18, 138, 66, [Delayed retry], detail: [key 7 rejected], kind: "state")
    #edge(138, 51, 183, 51) #edge(321, 51, 367, 51)
    #tag(112, 92, 118, [keys only grow]) #tag(294, 92, 118, [keys only grow])
    #node(183, 145, 322, 43, [Rollback that forgets 7 breaks the argument], kind: "boundary")
    #edge(69, 84, 183, 165, color: amber, dashed: true)
  ]
  == The delayed-replay theorem
  If $k in H$ before an arbitrary client runs, then $k$ is still in the successful-key set of every supported final state. A subsequent transfer with that key returns the same state and `false`, whatever amount it carries.

  The proof factors into `handle_remembers`, `every_client_remembers`, and `delayed_replay_ignored`. It uses the same return/call/sample induction as conservation.

  == A failure that still conserves money
  Suppose balances remain $(7,3)$ but a restore forgets key 7. A new request to pay 3 can change them to $(4,6)$. The total is still ten, yet the intended payment happened twice. Conservation alone cannot establish replay protection.

  #boundary[*Assumption exposed.* This failure is an illustrative extension of the tutorial, not a modeled restart transition in it. A deployed implementation must preserve the successful-key information across every restart permitted by its contract.]

  #note[*A stronger request format is a design choice.* Binding the key to sender, recipient, session, and payload prevents unrelated requests from being confused. Authentication and persistent deduplication must both be specified.]
]

#chapter("program", "Models / 01 · R01", "A client is a typed interaction tree", sources: ("Dovetail/Protocol/Language.lean", "docs/examples/RetryPayment.lean"))[
  An `Interface` gives a request type and a reply type for each request. `Program` describes a terminating client using returns, calls with continuations, and finite-support random choices. The client sees replies; it has no implicit access to service state.
  #fig(183, [A continuation selects the rest of the computation after a reply arrives.])[
    #node(170, 0, 165, 41, [call pay(k, a)])
    #node(0, 91, 200, 53, [next(true)], detail: [continue after a new transfer])
    #node(305, 91, 200, 53, [next(false)], detail: [continue after a rejection])
    #edge(215, 41, 101, 91) #tag(111, 51, 62, [Bool])
    #edge(290, 41, 406, 91) #tag(326, 51, 62, [Bool])
    #tag(40, 151, 425, [The two subtrees may issue different later requests.])
  ]
  == The actual tutorial client
  #block(fill: pale, inset: 10pt, radius: 3pt)[#snippet("retry-program")]
  This client uses `_` to discard both payment replies. The `balances` reply has type `Nat × Nat`; its continuation returns that pair.

  #reftable(
    [*Operation*], [*Meaning*],
    [`pure x`], [Finish and return x without changing service state.],
    [`call c next`], [Invoke c; continue from the returned state using its typed reply.],
    [`sample n p next`], [Draw from a law on `Fin n`; continue with the chosen index.],
    [`eval` / `run`], [Return a law on *state × result*. `run` first draws the initial state.],
  )
  #boundary[*Termination is not a uniform bound.* Reply types can be infinite. Every path terminates, but the number of calls need not have one fixed bound for all replies. Repeated processes and concurrent loops use separate interfaces.]
]

#chapter("probability", "Models / 02 · R02", "Keep the outcomes, not just the average", sources: ("Dovetail/Protocol/Language.lean", "Dovetail/Core.lean"))[
  A probability mass function, written $p:"PMF"(X)$, assigns total mass one to discrete outcomes. A random transfer of either two or four units produces two possible ledgers. The mean ledger is not itself an execution.
  #fig(199, [Illustrative finite sampling: both supported final states have total balance ten.])[
    #node(0, 66, 135, 59, [Start (10, 0)], detail: [fresh request key], kind: "state")
    #node(228, 5, 190, 58, [Pay 2 → (8, 2)], detail: [probability 1/2], kind: "state")
    #node(228, 135, 190, 58, [Pay 4 → (6, 4)], detail: [probability 1/2], kind: "state")
    #edge(135, 93, 228, 33) #edge(135, 99, 228, 164)
    #tag(136, 33, 89, [sample]) #tag(136, 139, 89, [sample])
    #tag(428, 20, 76, [total 10], color: teal)
    #tag(428, 150, 76, [total 10], color: teal)
  ]
  #reftable(
    [$delta_x$ / `pure`], [A deterministic law: return x with probability one.],
    [$"supp"(p)$], [The outcomes with nonzero probability mass.],
    [$p."map"(f)$], [Draw x from p, then return f(x). No new randomness.],
    [$p."bind"(k)$], [Draw x from p, then draw from the next law k(x).],
  )
  $ (p."bind"(k))(y)=sum_x p(x) k(x)(y) $
  == Why the observation is explicit
  `Program.run` retains both state and result. `Program.observe` maps this law through a chosen view. Hiding the successful-key set in a diagram does not hide it in the theorem: the observation function must perform that projection.

  #note[*Two kinds of claim.* An invariant holds at every supported state, including unlikely ones. A probability bound may allow failures and quantify their total probability. Expected conservation alone would be weaker than this example’s per-outcome conservation.]
]

#chapter("arena", "Models / 03", "One round with many participants", sources: ("Dovetail/Core.lean", "Dovetail/Controllers.lean"))[
  An arena describes the global state, each participant’s private input and actions, the environment’s actions, observation functions, and a transition law. Recommended participant strategies are defined separately from the arena’s permitted behavior.
  #fig(238, [All views come from the same pre-round history h. The transition emits the next state and events.])[
    #node(0, 73, 113, 65, [History h], detail: [states + actions\ + events], kind: "state")
    #node(165, 0, 162, 55, [Participant i], detail: [private input + view → aᵢ])
    #node(165, 91, 162, 55, [Other participants], detail: [their own inputs and views])
    #node(165, 182, 162, 55, [Environment], detail: [environment view → e])
    #edge(113, 93, 165, 28) #edge(113, 105, 165, 117) #edge(113, 125, 165, 210)
    #node(386, 83, 119, 76, [Transition K], detail: [state, e, joint action\ → state′, events], kind: "state")
    #edge(327, 28, 386, 94) #edge(327, 117, 386, 117) #edge(327, 210, 386, 149)
  ]
  $ e ~ eta(o_E (h)), quad a_i ~ sigma_i (theta_i,o_i (h)) $
  $ (s',z) ~ K(s,e,a) $
  Append the round to the history. If $R_t$ is its distribution after t rounds, then $R_(t+1)=R_t."bind"("next")$. The initial law may depend on the private input profile.

  == Information limits are part of the model
  A view may omit private balances, other reports, or scheduler information. Two histories with the same view and private input produce the same view-strategy action law. A theorem cannot later give that player more information without checking the consequences.

  #boundary[*Correlation and memory.* Ordinary actions are conditionally independent given their inputs and views. Pooled information, joint randomness, and retained private memory require the controller or coalition interfaces; they are not silently supplied by a view strategy.]
]

#chapter("process", "Models / 04 · R03", "Remember what happened last time", sources: ("Dovetail/Protocol/Process.lean", "Dovetail/Controllers.lean"))[
  A client waiting for a reply must remember which request it sent. A `Process` has an initial private-memory law and a local program for each activation. It can observe the supplied view, sample, emit an action, or wait.
  #fig(239, [Memory flows between activations. The supplied observation is fixed during each activation.])[
    #node(0, 0, 132, 65, [Memory m₀], detail: [request not yet sent], kind: "state")
    #node(186, 0, 132, 65, [Activation 1], detail: [observe · send key 7])
    #node(373, 0, 132, 65, [Memory m₁], detail: [waiting for key 7], kind: "state")
    #edge(132, 32, 186, 32) #edge(318, 32, 373, 32)
    #node(186, 105, 319, 43, [Not activated: retain exactly m₁], kind: "state")
    #edge(440, 65, 440, 105)
    #node(186, 192, 132, 45, [Activation 2], detail: [reply absent → retry])
    #node(0, 192, 132, 45, [Memory m₂], detail: [same request key], kind: "state")
    #edge(252, 148, 252, 192) #edge(186, 214, 132, 214)
  ]
  == The local program and the controller agree
  `Process.compile` translates a process to a private-memory controller. `Processes.execution_agreement` identifies the process execution law with `runControllers`, including retention of inactive participants’ memory.

  A local `wait` emits the designated idle action and stores the next memory. It does not force the environment to activate the process again. Scheduling assumptions belong to a separate part of the model.

  == A coalition is a more powerful controller
  Coalition processes can pool members’ private types and views, sample actions jointly, and keep shared private memory. A result against a single memoryless strategy does not automatically cover these deviations.

  #note[*Expressiveness versus implementation.* `Process.ofController` represents semantic controllers. This is a mathematical representation theorem, not a compiler from every Lean function to deployed machine code.]
]

#chapter("schedule", "Models / 05 · A07 / R04", "Delivery and processing are different steps", sources: ("Dovetail/Temporal.lean", "Dovetail/Protocol/Async/Execution.lean", "docs/guides/RELIABLE_BROADCAST.md"))[
  Sending a message can make it available to the network without placing it in the recipient’s inbox. Receipt can fill that inbox without scheduling the local operation that handles it. Progress needs the relevant steps to occur.
  #fig(175, [An illustrative execution: a message can wait in either gap.])[
    #node(0, 8, 133, 64, [Sent], detail: [packet may be delivered], kind: "state")
    #node(186, 8, 133, 64, [Received], detail: [packet is in the inbox], kind: "state")
    #node(372, 8, 133, 64, [Processed], detail: [local state is updated], kind: "state")
    #edge(133, 40, 186, 40) #edge(319, 40, 372, 40)
    #tag(125, 84, 71, [delivery]) #tag(310, 84, 75, [activation])
    #node(0, 124, 505, 43, [Fairness must cover both kinds of pending work], kind: "boundary")
  ]
  == Weak and strong fairness
  Weak fairness requires an action that is eventually always enabled to be taken infinitely often. Strong fairness also covers actions enabled infinitely often but interrupted repeatedly. “Enabled” and “taken” must be predicates of the actual execution.

  #reftable(
    [*Claim*], [*What it permits*],
    [Eventually served], [Any finite delay, however large, before a matching request completes.],
    [Served within k], [A fixed upper bound of k declared steps or time units.],
    [Permanent outage], [Can preserve safety while preventing all progress.],
  )
  == A countdown can remain at three forever
  If an activation decrements a positive counter, the counter is a useful termination measure. But an environment that never activates the process defeats termination. A decreasing measure and a scheduling premise solve different parts of the proof.

  #boundary[*Units matter.* An arena round, an asynchronous transition, a service call, and one second are different units. Fairness supplies no fixed latency bound. A deadline needs a timed model and bounded-response premises.]
]

#chapter("concurrent", "Models / 06 · R08 / R09", "Tasks share only what they are allowed to", sources: ("Dovetail/Protocol/Concurrent.lean", "Dovetail/Protocol/ConcurrentSafety.lean", "docs/reference/DSL_REFERENCE.md"))[
  `Concurrent.Code` models scheduled tasks, spawning and joining, FIFO channels, capability delegation, and iteration. A scheduler chooses task steps. The runtime checks ownership and channel permissions.
  #fig(230, [A task graph: possession of a channel identifier is not possession of its capability.])[
    #node(0, 0, 136, 58, [Parent task], detail: [owner Alice · capability c])
    #node(367, 0, 138, 58, [Child task], detail: [inherits owner and rights])
    #edge(136, 29, 367, 29) #tag(198, 6, 105, [spawn])
    #node(186, 92, 133, 58, [FIFO channel c], detail: [queue: [42]], kind: "state")
    #edge(91, 58, 186, 113) #tag(102, 77, 76, [send])
    #edge(319, 113, 412, 58) #tag(324, 76, 92, [receive])
    #node(0, 183, 136, 42, [Parent joins])
    #node(367, 183, 138, 42, [Child done: 42])
    #edge(367, 204, 136, 204) #tag(176, 180, 154, [owned child’s result])
  ]
  #reftable(
    [*Operation*], [*Boundary enforced by the runtime*],
    [`spawn` / `join`], [Fresh child identity; collect an owned child’s result. A running child blocks the join step.],
    [`newChannel`], [Allocate a fresh channel and its capability.],
    [`grant`], [Sender holds the capability; recipient task is allocated.],
    [`send` / `receive`], [Capability check before FIFO access. An authorized empty receive returns `none`.],
  )
  #boundary[*Task identity is not economic identity.* Tasks and channels can be allocated dynamically while the arena’s economic principals remain fixed. This does not establish resistance to false identities or general dynamic membership. In the mailbox example, deviations schedule owned tasks; they do not replace their code.]
]

#chapter("refinement", "Models / 07 · P20 / R10", "Replace an operation and preserve its meaning", sources: ("Dovetail/Protocol/Language.lean", "Dovetail/Protocol/Refinement.lean"))[
  A high-level request can be implemented by a lower-level program. Linking substitutes that program at each call site. The theorem compares entire final state/result distributions for every client.
  #fig(215, [The linking square commutes: both routes produce exactly the same law.])[
    #node(0, 0, 184, 69, [High-level client p], detail: [calls an implemented service])
    #node(320, 0, 185, 69, [Linked client], detail: [high calls replaced by low programs])
    #edge(184, 35, 320, 35) #tag(218, 10, 70, [link])
    #node(0, 149, 184, 58, [State × result law], kind: "state")
    #node(320, 149, 185, 58, [State × result law], kind: "state")
    #edge(92, 69, 92, 149) #tag(1, 96, 182, [run implemented service])
    #edge(412, 69, 412, 149) #tag(321, 96, 182, [run lower service])
    #tag(218, 167, 70, [=], color: teal, size: 23pt)
  ]
  $ "run"(S,"link"(p,c)) = "run"("implemented"(S,c),p) $
  == A “pay, then read” implementation
  Replace `payAndRead` by a payment call followed by a balance query. `run_link` says this agrees with a service whose handler is defined by exactly those two lower calls. Both sides retain the lower service’s state.

  Relational refinement goes further: define how concrete state projects to abstract state, relate the initial laws, and prove a per-call simulation. The library lifts these local obligations to all client programs.

  #boundary[*Interleaving needs its own model.* Another task might change a balance between the two calls. Serial linking does not make them one atomic concurrent operation. Extra timing, ports, crash behavior, or observations also need to be represented before transporting a property.]
]

#chapter("temporal", "Properties / 01 · P01 / P02 / P13 / P14", "Read a property along a timeline", sources: ("Dovetail/Temporal.lean", "Dovetail/Properties/Trace.lean"))[
  Let $rho(t)$ be the state at time t. Safety restricts every point on the trace. Liveness promises that a desired point will eventually appear. Persistence keeps a fact true after it first becomes true.
  #fig(221, [Dots are successive states; each row illustrates a different predicate.])[
    #tag(0, 18, 108, [Safety: I], color: ink)
    #edge(132, 31, 500, 31, color: rule)
    #for x in (140, 210, 280, 350, 420) { dot(x, 16, [I]) }
    #tag(0, 77, 108, [Response: P → Q], color: ink)
    #edge(132, 90, 500, 90, color: rule)
    #dot(140, 75, [P], fill: ice, color: blue)
    #dot(210, 75, [·]) #dot(280, 75, [·]) #dot(350, 75, [Q]) #dot(420, 75, [·])
    #tag(0, 136, 108, [Finality: value v], color: ink)
    #edge(132, 149, 500, 149, color: rule)
    #dot(140, 134, [·]) #dot(210, 134, [v]) #dot(280, 134, [v]) #dot(350, 134, [v]) #dot(420, 134, [v])
    #tag(131, 191, 365, [time → · any finite delay may precede Q])
  ]
  #reftable(
    [Safety], [$forall t, I(rho(t))$. Nothing forbidden is ever reached.],
    [Liveness], [$exists t, Q(rho(t))$. Something desired eventually occurs.],
    [LeadsTo], [$forall t, P(rho(t)) => exists u>=t, Q(rho(u))$.],
    [Within k], [The matching response occurs for some $u in [t,t+k]$.],
    [Finality], [Once key k is finalized with value v, that same keyed fact persists.],
  )
  == Name the request being completed
  “Some request eventually succeeds” can hold while Alice’s request waits forever. Availability and censorship-resistance claims should quantify over identified eligible requests and require a matching completion.

  #boundary[*Independent guarantees.* An idle system can satisfy safety and never terminate. Two nodes can each preserve a different finalized value. Finality alone does not establish agreement, and fairness alone does not establish a fixed deadline.]
]

#chapter("auth", "Properties / 02 · P03 / P05 / P07", "Authorize, deduplicate, and settle together", sources: ("Dovetail/Properties/Trace.lean", "docs/reference/PROPERTY_REFERENCE.md"))[
  Three requirements often appear together in a payment design. Authentication connects an accepted action to a prior matching authorization. Replay resistance limits repeated effects. Atomicity couples the participants’ effects.
  #fig(217, [A schematic event order. A repeated authentic message still needs a deduplication guard.])[
    #node(0, 0, 140, 62, [running(k)], detail: [matching peer/role\ session/payload])
    #node(182, 0, 140, 62, [commit(k)], detail: [must have a prior\ matching witness])
    #node(365, 0, 140, 62, [effect(k)], detail: [one effect index\ per key])
    #edge(140, 31, 182, 31) #edge(322, 31, 365, 31)
    #node(0, 125, 203, 72, [Abort], detail: [no commitment\ no participant effects], kind: "boundary")
    #node(302, 125, 203, 72, [Commit], detail: [payer debited AND\ payee credited], kind: "state")
    #tag(211, 150, 83, [all-or-none], color: ink)
  ]
  == A signature can authenticate a replay
  A valid signed request remains valid when copied. Authentication says who authorized what; it does not say the request is fresh. Nonces, session identifiers, sequence numbers, or successful-key state must enforce the freshness policy.

  == One witness or a distinct witness for every commit?
  Ordinary authentication requires each commit to have a matching earlier running event. Injective authentication additionally prevents different commits from reusing one matching witness. The encoded key must carry all fields the claim intends to bind.

  #note[*Atomic settlement.* In the trace predicate, every effect implies commitment, commitment implies every participant’s effect, and abort excludes both. Eventual resolution and persistence after commitment are separate properties.]

  #boundary[*Event order.* If one transition emits several events, their list must be flattened into a definite event order before comparing indices. A state diagram without that order is insufficient for an authentication proof.]
]

#chapter("agreement", "Properties / 03 · P04 / P09", "Agreement compares different decision times", sources: ("Dovetail/Properties/Trace.lean", "docs/guides/RELIABLE_BROADCAST.md"))[
  Honest participants need not decide simultaneously. Agreement says that any two honest decisions, even at different times, carry the same value. Byzantine resistance quantifies over the allowed faulty sets and all their permitted executions.
  #fig(236, [Two size-five quorums among seven identities intersect in at least three identities.])[
    #tag(0, 0, 505, [n = 7 · f = 2 · quorum size n − f = 5], color: ink, size: 11pt)
    #for i in range(7) { dot(35 + 65 * i, 49, str(i + 1), fill: if i >= 2 and i <= 4 { pale } else { ice }, color: if i >= 2 and i <= 4 { teal } else { blue }) }
    #edge(47, 97, 307, 97, arrow: false)
    #tag(68, 105, 215, [quorum A: 1, 2, 3, 4, 5])
    #edge(177, 146, 437, 146, arrow: false, color: blue)
    #tag(201, 156, 220, [quorum B: 3, 4, 5, 6, 7])
    #node(97, 192, 312, 42, [Intersection {3, 4, 5}: at least one honest], kind: "state")
  ]
  $ |Q_1 inter Q_2| >= 2(n-f)-n = n-2f > f $
  If honest members cannot support conflicting values in the relevant phase, the honest member in the intersection rules out conflicting qualifying sets. Distinct authenticated identities must be counted; duplicating packets cannot enlarge a quorum.

  == Strengthen the conclusion across time
  Snapshot agreement concerns a single state. To obtain the trace property, prove that recorded honest decisions persist, then compare decisions at the later of their two times. `agreement_of_persistence` supplies this pattern.

  #boundary[*Thresholds are protocol-specific.* The inequality here uses the broadcast condition $n>3f$. It is one ingredient of its proof, not a universal recipe for consensus. Agreement also does not prove that anyone eventually decides.]
]

#chapter("privacy", "Properties / 04 · P08 / P12", "Privacy compares what can be observed", sources: ("Dovetail/Properties/Privacy.lean", "docs/reference/PROPERTY_REFERENCE.md", "docs/guides/USE_CASES.md"))[
  Choose two inputs the observer should have difficulty distinguishing. Run the same specified interaction on each, project to the observer’s view, and compare those output distributions. Private internal states need not be equal.
  #fig(218, [Illustrative randomized response: output 1 is three times as likely under secret 1.])[
    #node(0, 0, 134, 50, [Secret bit 0], kind: "state")
    #node(0, 123, 134, 50, [Secret bit 1], kind: "state")
    #edge(134, 25, 177, 25) #edge(134, 148, 177, 148)
    #tag(187, 0, 85, [output 0]) #bar(275, 0, 150, [3/4])
    #tag(187, 37, 85, [output 1]) #bar(275, 37, 50, [1/4], color: blue)
    #tag(187, 123, 85, [output 0]) #bar(275, 123, 50, [1/4])
    #tag(187, 160, 85, [output 1]) #bar(275, 160, 150, [3/4], color: blue)
    #tag(155, 197, 350, [Bar lengths encode exact probabilities, not samples.])
  ]
  == Three comparison strengths
  *Perfect privacy* requires equal observed laws for inputs with the same permitted public information. *Statistical privacy* allows an additive event-probability difference. *Differential privacy* protects adjacent inputs using a multiplicative factor and optional additive slack:
  $ L(x)[B] <= exp(epsilon) L(y)[B]+delta, quad epsilon>=0. $
  Here B is any event in the output space. For the diagram, $epsilon=ln 3$ and $delta=0$; symmetry gives both directions. Two independent responses can have a ratio of $3^2=9$.

  #boundary[*Include the whole intended view.* Queries, replies, refusals, public accounting, adversary memory, timing, and logs can all reveal information. A theorem about a released bit alone does not protect additional secret-dependent outputs.]
]

#chapter("incentive", "Properties / 05 · P11 / P15", "Truthfulness is a payoff inequality", sources: ("Dovetail/GameTheory.lean", "Dovetail/OperationalContext.lean", "docs/guides/COMBINATORIAL_AUCTION.md"))[
  A protocol can be safe while rewarding dishonest behavior. To study incentives, define the true value, payment, outside option, information, and allowed deviations. For quasilinear preferences, utility is value received minus payment.
  #fig(181, [Illustrative second-price auction: true value 8, highest competing bid 5, no fees.])[
    #tag(0, 9, 160, [Report 8: win, pay 5], color: ink)
    #bar(180, 6, 180, [utility 3])
    #tag(0, 63, 160, [Report 4: lose], color: ink)
    #dot(180, 58, [0], diameter: 24)
    #tag(212, 62, 150, [utility 0])
    #tag(0, 117, 160, [Report 12: win, pay 5], color: ink)
    #bar(180, 114, 180, [utility 3], color: blue)
    #tag(0, 157, 505, [Truthful utility is at least as large as utility from any report.])
  ]
  == Hold the right quantities fixed
  Dominant-strategy incentive compatibility (DSIC) compares truthful reporting with every alternative report, against every report profile of the others:
  $ u_i (theta_i,M(theta_i,b_(-i))) >= u_i (theta_i,M(b'_i,b_(-i))). $
  The truth $theta_i$ stays fixed on both sides. A deviation changes the message sent, not the participant’s actual preferences.

  == A weaker equilibrium and a separate participation test
  Nash equilibrium fixes the other players at the proposed profile. An $epsilon$-Nash condition allows improvement up to $epsilon>=0$. Individual rationality (IR) compares the truthful or equilibrium payoff with an explicit outside option.

  #boundary[*Changing utility changes the claim.* In the picture, utility is 3. A participation fee of 4 makes it −1, below a zero outside option. DSIC under value-minus-payment utility does not prove willingness to participate after adding fees, delays, or externalities.]
]

#chapter("coalition", "Properties / 06 · P10", "A group can win in several different senses", sources: ("Dovetail/GameTheory.lean", "docs/guides/SHARED_INFRASTRUCTURE.md"))[
  Fix a nonempty coalition and the same true values before and after its attack. Let $Delta_i=U'_i-U_i$ be each member’s utility change. Three resistance notions rule out different regions of possible change vectors.
  #fig(239, [Two-member examples. “Yes” means this change vector is profitable by that criterion.])[
    #node(0, 0, 140, 50, [Changes (+1, +1)], detail: [both strictly gain])
    #node(0, 85, 140, 50, [Changes (+1, 0)], detail: [one gains; one indifferent])
    #node(0, 170, 140, 50, [Changes (+3, −1)], detail: [total gain, one member loses])
    #node(185, 0, 320, 50, [Strong: yes · Pareto: yes · Total: yes])
    #node(185, 85, 320, 50, [Strong: no · Pareto: yes · Total: yes])
    #node(185, 170, 320, 50, [Strong: no · Pareto: no · Total: yes])
    #edge(140, 25, 185, 25) #edge(140, 110, 185, 110) #edge(140, 195, 185, 195)
  ]
  #reftable(
    [Strong Nash], [Rules out every member becoming strictly better off.],
    [No Pareto gain], [Rules out all members weakly gaining and at least one strictly gaining.],
    [Transferable], [Rules out an increase in the sum of member utilities; relevant when gains can compensate losses.],
  )
  == Randomness and uncertain values are different averages
  A theorem can fix true values and average over the coalition’s correlated attack randomness. That does not imply a guarantee for agreements made before the values themselves are drawn. Private memory, joint randomization, and pooled views must also be part of the deviation model.

  #boundary[*The shared-infrastructure qualification.* The general result rules out Pareto gains at fixed values without side payments. The stronger individual bound and balanced-transfer guarantee apply to coalitions entirely contained in the truthful served set. The repository also exhibits a bribery boundary involving an unserved participant.]
]

#chapter("cost", "Properties / 07 · P18 / P19", "Count declared resources; expose usable evidence", sources: ("Dovetail/Protocol/Cost.lean", "Dovetail/Properties/Trace.lean"))[
  Cost and accountability require explicit outputs. A cost proof must name what it counts. An accountability proof must connect a violation to available evidence and ensure that the evidence never blames an honest participant.
  #fig(164, [A unit-call meter counts the tutorial’s three calls; it does not measure the host’s work.])[
    #node(0, 0, 130, 63, [pay], detail: [used: 0 → 1])
    #node(187, 0, 130, 63, [retry pay], detail: [used: 1 → 2])
    #node(375, 0, 130, 63, [balances], detail: [used: 2 → 3])
    #edge(130, 31, 187, 31) #edge(317, 31, 375, 31)
    #node(0, 112, 505, 43, [3 calls ≠ 3 packets ≠ 3 CPU instructions ≠ 3 seconds], kind: "boundary")
  ]
  == Attach the meter to the semantics
  `Service.metered` adds accumulated cost. Erasing the meter preserves the original behavior. For a deterministic request list, `eval_requests_metered` equates unit call cost with the list length. An expensive optimizer behind one call can still perform substantial internal work.

  #fig(111, [Accountability is an execution property about evidence that actually becomes available.])[
    #node(0, 16, 129, 58, [Violation])
    #node(186, 16, 132, 58, [Evidence arrives], detail: [at a modeled observer])
    #node(374, 16, 131, 58, [Faulty identity], detail: [sound blame])
    #edge(129, 45, 186, 45) #edge(318, 45, 374, 45)
  ]
  Two conflicting signed messages may be evidence, but a verifier cannot use one it never receives. The execution family must be nonempty; a universal claim over no runs would give no operational guarantee.

  #boundary[*Evidence is not automatically causality.* Soundly identifying a faulty actor and proving that actor caused the failure are different claims. Likewise, a logical-message bound excludes retries or bytes unless the chosen cost projection counts them.]
]

#chapter("auction", "Worked study / 01 · P11 / P15 / P16", "Choose the allocation, then price its impact", sources: ("docs/guides/COMBINATORIAL_AUCTION.md", "Dovetail/Mechanisms/Groves.lean"))[
  There are two resources. A values the pair at 9, B values the first at 6, and C values the second at 5. Exact welfare maximization compares feasible allocations, including splitting the resources.
  #fig(177, [The split has value 11. A highest-single-bid shortcut would choose value 9.])[
    #node(0, 0, 180, 42, [Both resources → A])
    #bar(209, 8, 180, [value 9], color: blue)
    #node(0, 75, 180, 42, [First → B · second → C])
    #bar(209, 83, 220, [value 11])
    #tag(0, 143, 505, [Fixed feasible menu + public tie order + reported values])
  ]
  == Charge the loss imposed on everyone else
  For the selected allocation $a^*$ from the fixed feasible menu $cal(F)$, bidder i pays
  $ p_i = max_(a in cal(F)) sum_(j != i) b_j (a) - sum_(j != i) b_j (a^*). $
  Call the first maximum $H_i (b_(-i))$. Without B’s value, the best alternative gives both resources to A, worth 9 to the others. In the chosen split, C gets value 5. Thus B pays $9-5=4$. Similarly C pays $9-6=3$, and A pays zero. True utilities are $(0,2,2)$.

  == Why truthful reporting works
  With others’ reports fixed, i’s true utility is
  $ v_i (a^*) + sum_(j != i) b_j (a^*) - H_i (b_(-i)). $
  The last term does not depend on i’s report. Truthful reporting makes the allocation rule maximize the first two terms. This gives the general DSIC argument; checking only the displayed numbers would not.

  #boundary[*Separate mechanism and deployment.* Nonnegative valuations and the feasible menu matter for participation claims. The funded service additionally enforces admission and settlement. Exact maximization need not be computationally cheap, and unilateral truthfulness does not rule out profitable collusion.]
]

#chapter("sharing", "Worked study / 02 · P10", "Recompute shares when users drop out", sources: ("docs/guides/SHARED_INFRASTRUCTURE.md", "Dovetail/Mechanisms/CostSharing/Resources.lean"))[
  Three organizations want the same resource, costing 12. Their values are 8, 7, and 3. Start with everyone, split the cost equally, and remove users whose value is below their proposed share. Recompute until nobody leaves.
  #fig(230, [Illustrative one-resource instance of the cost-sharing rule. Values and costs use exact arithmetic.])[
    #node(0, 0, 143, 79, [A · value 8], detail: [share 4 · stays])
    #node(181, 0, 143, 79, [B · value 7], detail: [share 4 · stays])
    #node(362, 0, 143, 79, [C · value 3], detail: [share 4 · leaves], kind: "boundary")
    #node(0, 154, 143, 70, [A served], detail: [pay 6 · utility 2], kind: "state")
    #node(181, 154, 143, 70, [B served], detail: [pay 6 · utility 1], kind: "state")
    #node(362, 154, 143, 70, [C unserved], detail: [pay 0 · utility 0], kind: "state")
    #edge(71, 79, 71, 154) #edge(252, 79, 252, 154) #edge(433, 79, 433, 154, color: amber)
    #tag(99, 104, 306, [two remaining users → 12/2 = 6 each])
  ]
  == Extend to overlapping resource needs
  Split each resource’s activation cost among its current users, then sum the shares for each organization. Each served organization receives its complete public bundle; unserved organizations pay nothing. For n participants, at most n removal passes are needed.

  The key monotonicity fact is that removing potential users cannot reduce a remaining user’s share. The proof uses this to relate attacked served sets to the truthful set. Separate arguments handle correlated randomized attacks, rather than inferring their result from deterministic reports alone.

  #note[*Guarantees have different scopes.* Exact cost recovery and fixed-value no-Pareto-gain results apply under the defined reports, needs, and utility. For coalitions of truthful beneficiaries, the stronger bound survives balanced internal transfers.]

  #boundary[*What stays fixed.* Resource needs and identities are public model inputs. Rounding rational shares, changing identities, or insuring losses across future value realizations changes the problem. A pass bound is not a machine-time bound.]
]

#chapter("survey", "Worked study / 03 · P12", "Budget the entire adaptive transcript", sources: ("docs/guides/PRIVATE_SELECTION.md", "Dovetail/Protocol/PrivateService.lean"))[
  A private-selection service returns a useful candidate without revealing exact database scores. A persistent budget limits accepted queries. The same client may choose each next query from its previous replies.
  #fig(179, [With two tokens, the third call is refused. The refusal is included in the protected public view.])[
    #node(0, 0, 140, 75, [Query 1], detail: [budget 2 → 1\ release answer y₁])
    #node(183, 0, 140, 75, [Query 2 = f(y₁)], detail: [budget 1 → 0\ release answer y₂])
    #node(365, 0, 140, 75, [Query 3], detail: [budget stays 0\ return none], kind: "boundary")
    #edge(140, 37, 183, 37) #edge(323, 37, 365, 37)
    #node(0, 126, 505, 43, [Protected: queries + answers + refusals + budget + client result], kind: "state")
  ]
  == Exact weights, exact probabilities
  For public database size N, candidate score s, and positive integers $p>=q$, assign weight $p^s q^(N-s)$. A private uniform ticket realizes probabilities proportional to $exp(ln(p/q) s)$. Replacing one record changes each score by at most one.

  One query has pure-DP cost $2 ln(p/q)$. A service with B tokens protects its complete transcript with $epsilon=2 B ln(p/q)$, $delta=0$, for every terminating adaptive randomized client using that API. Exhausted calls do not inspect the database.

  == Why an implementation detail can invalidate privacy
  For the repository’s example, weights $[8,8,64]$ become $[4,16,32]$ on a neighboring database. Candidate probabilities satisfy the bound, but the ticket totals are 80 and 52. Publishing that deterministic total distinguishes the two inputs perfectly.

  #boundary[*The observation contract matters.* The database, sampler coins, ticket allocation, and secret-dependent timing are outside the public view. The exact ticket sampler is a reference construction; it can use exponentially many tickets and does not establish efficient or constant-time sampling.]
]

#chapter("broadcast", "Worked study / 04 · P04 / P09", "ECHO establishes support; READY spreads it", sources: ("docs/guides/RELIABLE_BROADCAST.md", "docs/reference/PROPERTY_REFERENCE.md"))[
  In reliable broadcast, one designated source proposes a value. It may equivocate or stop. With $n>3f$, authenticated distinct identities, and at most f static faults, honest participants execute these local rules.
  #fig(257, [Three local guards for a valid value and an empty output slot. Counts use distinct senders in this recipient’s inbox; multicast does not itself deliver a packet.])[
    #node(0, 0, 265, 52, [First valid INIT from source])
    #node(340, 0, 165, 52, [Multicast ECHO once])
    #edge(265, 26, 340, 26)
    #node(0, 86, 265, 80, [n − f matching ECHOs\ OR\ f + 1 matching READYs])
    #node(340, 100, 165, 52, [Multicast READY once])
    #edge(265, 126, 340, 126)
    #node(0, 200, 265, 52, [2f + 1 matching READYs])
    #node(340, 200, 165, 52, [Deliver value once])
    #edge(265, 226, 340, 226)
  ]
  == Example thresholds: four nodes, one fault
  Three matching ECHOs can trigger READY; two matching READYs can also trigger it; three READYs permit delivery. A node’s READY value need not equal its earlier ECHO value. This amplification lets a correct value propagate after a faulty source sent conflicting initial messages.

  == State exactly which progress is promised
  Agreement and integrity hold under the permitted Byzantine transitions. Under the required delivery and processing fairness, a valid honest source’s input is eventually delivered. If one honest participant delivers, all honest participants eventually deliver that same value.

  #boundary[*No universal source-completion promise.* A faulty source may remain silent. An honest source with an invalid input cannot force delivery. Byzantine reliable broadcast for one source and session is not by itself a complete multi-proposer consensus protocol.]
]

#chapter("budgeting", "Worked study / 05 · P17", "Representation is a claim about every group", sources: ("docs/research/PARTICIPATORY_BUDGETING.md", "Dovetail/Institutions/ParticipatoryBudgeting/Model.lean"))[
  A treasury chooses public projects under budget B. Voters report additive nonnegative integer scores. Full Justified Representation (FJR) protects every cohesive group, including overlapping groups, against its proportionally affordable alternatives.
  #fig(192, [Illustrative requirement: a group of three among six can justify a bundle costing at most half the budget.])[
    #for i in range(6) { dot(27 + 77 * i, 4, str(i + 1), fill: if i < 3 { pale } else { ice }, color: if i < 3 { teal } else { blue }, diameter: 38) }
    #node(0, 78, 210, 81, [Group S = {1, 2, 3}], detail: [B = 12 · cost(T) = 6\ every member values T at least 2])
    #node(295, 78, 210, 81, [Required of chosen W], detail: [some member of S\ gets utility at least 2], kind: "state")
    #edge(210, 118, 295, 118)
    #tag(0, 170, 505, [6 × 6 ≤ 3 × 12 · the group’s proportional affordability test])
  ]
  $ n C(T)<=|S|B quad and quad (forall i in S, u_i (T)>=beta) $
  $ => exists i in S, u_i (W)>=beta. $
  The quantifiers range over every nonempty S, alternative bundle T, and natural threshold $beta$. The guarantee concerns *some member* of each qualifying group. It does not promise the specific bundle T or equal benefit to every member.

  == Allocation and settlement are separate stages
  The checked construction establishes FJR, budget feasibility, and exhaustiveness. Approval ballots use residual-budget allocation; general integer scores use a cohesive-group construction. The settlement service then pays for selected projects with conservation and replay guards.

  #boundary[*Fairness is not strategyproofness.* The guarantee is at the accepted reported profile. A profitable misreport exists in the development. A count of settlement calls also does not measure the internal cost of searching for a fair allocation.]
]

#chapter("atlas", "Worked studies / further directions", "The same method reaches other domains", sources: ("docs/bitcoin/BITCOIN.md", "docs/guides/STABLECOINS.md", "docs/guides/USE_CASES.md"))[
  Each development chooses a different state, transition rule, adversary, and requirement. The reusable method is to identify those objects, connect an execution to its property, and state what the proof leaves open.
  #fig(210, [Two schematic models. Arrows show modeled transformations, not an end-to-end deployment theorem.])[
    #tag(0, 0, 505, [BITCOIN · validation state], color: teal)
    #node(0, 27, 132, 62, [Transaction bytes])
    #node(187, 27, 132, 62, [Parse and check], detail: [UTXOs · scripts])
    #node(373, 27, 132, 62, [Updated UTXOs], detail: [or rejection], kind: "state")
    #edge(132, 58, 187, 58) #edge(319, 58, 373, 58)
    #tag(0, 115, 505, [STABLECOINS · redemption state], color: teal)
    #node(0, 145, 132, 62, [Liabilities + reserve], kind: "state")
    #node(187, 145, 132, 62, [Redeem or run])
    #node(373, 145, 132, 62, [Remaining backing], detail: [check the invariant], kind: "state")
    #edge(132, 176, 187, 176) #edge(319, 176, 373, 176)
  ]
  #reftable(
    [*Development*], [*Result to look for, and its boundary*],
    [Bitcoin], [UTXO/supply safety, wire and Script semantics, fork choice, and a separate IID mining-race bound. Full algorithm correspondence and network settlement remain incomplete.],
    [Stablecoins], [Rational-run models, reserve redemption, endogenous demand conditions, and collateral bounds. Conclusions follow the modeled prices, demand, and utility.],
    [Fragment funding], [Coalition resistance under fragmentation of fixed workloads; subset-only demand and no-transfer restrictions matter.],
    [Multi-unit auctions], [A proved fixed-range lower bound and tight baseline; the unrestricted research target remains unresolved.],
    [Small use cases], [Voting, matching, congestion, procurement, committees, surveys, and checked strategic or consensus failures.],
  )
  #note[*Read the protocol catalog as an index.* A `boundary/...` or `mutation/...` requirement may certify that a desirable claim fails. Verification establishes the listed proposition, including when that proposition is a counterexample.]
]

#chapter("assurance", "Premises / 01", "A model theorem and a platform contract", sources: ("Dovetail/Protocol/Assurance.lean", "Dovetail/Protocol/Assumptions.lean", "docs/reference/ASSUMPTIONS.md"))[
  A theorem can say: for every platform satisfying these predicates, the desired property holds. Those predicates are explicit mathematical premises. Permitting them in a policy does not establish that a particular machine satisfies them.
  #fig(263, [The deployment argument receives evidence for each required premise.])[
    #node(0, 0, 219, 67, [Verified model], detail: [defined transitions\ + property proof])
    #node(285, 0, 220, 67, [Actual platform], detail: [storage · ports\ observations · timing], kind: "state")
    #node(285, 109, 220, 59, [Contract evidence], detail: [does this platform realize\ the declared behavior?], kind: "boundary")
    #edge(395, 67, 395, 109, color: amber)
    #node(86, 214, 333, 43, [Conditional guarantee about the platform])
    #edge(109, 67, 174, 214) #edge(395, 168, 334, 214)
  ]
  == Distinguish the three audit layers
  *Logical axioms* are foundational proof dependencies. The production audit permits `propext`, `Classical.choice`, and `Quot.sound`; unfinished proofs and extra axioms fail.

  *Declared premises* are typed predicates passed to conditional arguments. Packages group their names; allow/ban policy constrains those dependencies. The assurance includes a witness that its external predicates can hold together.

  *Model choices* include the transition rules, observation function, identities, utilities, prior support, and allowed adversaries. These are definitions, not automatically switchable assumptions. Their adequacy still needs review.

  #boundary[*A policy is not a deployment certificate.* Strict assumption mode requires the typed metadata. It does not prove that the inventory captures every relevant physical behavior or that allowed premises hold on the chosen platform.]
]

#chapter("assumptions-a", "Assumption reference / A01–A05", "Check the boundary before the first step", sources: ("docs/reference/ASSUMPTIONS.md", "docs/reference/PROPERTY_REFERENCE.md"))[
  These IDs match *Dovetail by example*. Each names a kind of obligation, not a universal assumption that every model must make. Use the predicates actually named in the selected assurance record.
  #fig(132, [A local correctness proof has both an initial-state obligation and a transition obligation.])[
    #node(0, 4, 150, 65, [A02 · Start correctly], detail: [initial states satisfy I], kind: "state")
    #node(201, 4, 150, 65, [A01 · Step correctly], detail: [every allowed step preserves I])
    #edge(150, 36, 201, 36)
    #node(402, 4, 103, 65, [I still holds], kind: "state")
    #edge(351, 36, 402, 36)
    #tag(0, 96, 505, [Correct transitions preserve an incorrect total too; initialization matters.])
  ]
  #reftable(
    [*Premise*], [*Concrete meaning and failure to look for*],
    [A01\ Operation conformance], [The actual operation obeys the declared transition contract. Crediting the wrong amount or deleting successful keys breaks the payment model. A harmless refusal may preserve safety under a weaker contract, while changing exact behavior and progress.],
    [A02\ Initialization], [Every supported initial state meets the precondition. Conservation from total 9 does not establish an intended total of 10. Initial ownership and previous successful keys may need additional conditions.],
    [A03\ Membership], [Actions attributed to an identity have the required provenance. A coalition may control its own ports, not overwrite an honest bidder’s slot. Authentication alone does not limit how many identities one person has.],
    [A04\ Fault threshold], [The faulty set lies within the theorem’s bound and identity model. With broadcast’s $n>3f$, quorum intersections contain an honest participant. Exceeding the bound invalidates that argument.],
    [A05\ Observation boundary], [The actual observer sees no more than the stated view or an allowed postprocessing of it. Constant replies do not protect a secret-dependent timing channel.],
  )
  #note[*Weaken deliberately.* A safety proof may tolerate extra stuttering steps. A provenance-free set-union board may converge under eventual exchange, but it cannot establish authorship or one-person-one-vote. Changing the assumption may require changing the promised property.]
]

#chapter("assumptions-b", "Assumption reference / A06–A10", "Freshness, progress, integrity, and payoffs", sources: ("Dovetail/Protocol/AssumptionContracts.lean", "docs/reference/ASSUMPTIONS.md", "docs/guides/SHARED_INFRASTRUCTURE.md"))[
  These conditions constrain different parts of an execution. None follows merely from calling a service “trusted,” “sealed,” or “responsive.”
  #fig(133, [An authentic older snapshot is still old; a larger version can still carry corrupted data.])[
    #node(0, 0, 140, 67, [Version 6], detail: [key 7 remembered], kind: "state")
    #node(188, 0, 140, 67, [Restore version 5], detail: [key 7 forgotten], kind: "boundary")
    #node(375, 0, 130, 67, [Forge version 7], detail: [key 7 forgotten], kind: "boundary")
    #edge(140, 33, 188, 33, color: amber)
    #tag(0, 93, 252, [A09 excludes rollback])
    #tag(265, 93, 240, [A09 alone does not bind payload])
  ]
  #reftable(
    [*Premise*], [*Concrete meaning and failure to look for*],
    [A06\ Private randomness], [The sampler has the declared conditional law and its coins stay private. If one hidden bit K is reused to release K and K xor b, each marginal is uniform but the pair reveals b.],
    [A07\ Fairness / response], [Pending honest work is eventually delivered and processed, or meets an explicit bounded-response contract. A responsive actor can still give a wrong answer; value correctness is separate.],
    [A08\ Code/data integrity], [Interference preserves specified code and payload fields. Authorized updates can still change them. An operation that prints the payload while preserving all fields violates secrecy, not these integrity equations.],
    [A09\ No rollback], [The chosen version cannot decrease under the interference interface. A monotone version alone neither binds the payload to that version nor proves availability.],
    [A10\ Utility fidelity], [Actual payoff matches the modeled value, charge, costs, and outside option. Bribes, resale, fees, externalities, or cross-type insurance can change which deviations are profitable.],
  )
  #boundary[*When comparing alternatives.* Fresh independent randomness is one sufficient contract. A weaker conditional-distribution bound can also support a quantitative privacy result, with a different budget. Marginal randomness or an informal secrecy label is not enough.]
]

#chapter("primitives-a", "Primitive reference / R01–R05", "Build interactions from explicit operations", sources: ("docs/reference/DSL_REFERENCE.md", "Dovetail/Protocol/Language.lean", "Dovetail/Primitives/Interface.lean"))[
  A primitive supplies specified behavior. The protocol combines primitives, and its proof uses that behavior. This page maps the first five primitive IDs to the pictures already developed.
  #fig(167, [A participant observes, remembers, sends, and later resumes. The network has its own steps.])[
    #node(0, 0, 137, 63, [View + memory], detail: [what this actor knows], kind: "state")
    #node(183, 0, 137, 63, [Local program], detail: [sample · choose action])
    #node(367, 0, 138, 63, [Authenticated send], detail: [who issued the message])
    #edge(137, 31, 183, 31) #edge(320, 31, 367, 31)
    #node(183, 113, 322, 45, [Schedule receipt and process a reply])
    #edge(436, 63, 436, 113)
  ]
  #reftable(
    [*Primitive*], [*Contract and limits*],
    [R01\ Typed stateful calls], [A request c has a reply type R(c). Invocation returns a next state and reply; later calls retain that state. Types prevent mismatched replies, while guards enforce authorization. See p. #pageof("program").],
    [R02\ Sampling / sequencing], [Draw from a specified law, then continue. `bind` passes the chosen outcome into the next probabilistic computation. An abstract PMF need not be an executable sampler. See p. #pageof("probability").],
    [R03\ Private-memory processes], [Each activation reads a supplied view and retains next memory. Waiting emits an idle action; it does not force future activation. See p. #pageof("process").],
    [R04\ Explicit scheduling], [The environment selects operational steps. Sending, receiving, and processing may be separate. The schedule may starve a task unless a premise prevents it. See p. #pageof("schedule").],
    [R05\ Authenticated provenance], [An ideal provenance rule distinguishes issued messages from forgeries under its compromise model. Accepting the same authentic message twice is still possible; freshness needs a protocol rule. See p. #pageof("auth").],
  )
  #note[*Primitives are not physical implementations.* “Authenticated” and “private” describe specified interfaces and views here. Cryptographic, network, and hardware realizations need the corresponding implementation argument.]
]

#chapter("primitives-b", "Primitive reference / R06–R10", "Coordinate updates without confusing freshness", sources: ("Dovetail/Primitives/AtomicStore.lean", "Dovetail/Primitives/Hardware.lean", "Dovetail/Protocol/Concurrent.lean"))[
  Versioned updates and sealed snapshots have different contracts. So do knowing an identifier and possessing permission, or substituting two calls and making them atomically concurrent.
  #fig(141, [A compare-and-advance register: the second caller’s expected version is stale.])[
    #node(0, 0, 134, 71, [Register (4, 10)], detail: [version 4 · payload 10], kind: "state")
    #node(187, 0, 134, 71, [Expect 4, write 7], detail: [success → (5, 7)])
    #node(373, 0, 132, 71, [Expect 4, write 6], detail: [reject → (5, 7)], kind: "boundary")
    #edge(134, 35, 187, 35) #edge(321, 35, 373, 35)
    #tag(0, 103, 505, [The guarantee uses one shared register for the relevant identity.])
  ]
  #reftable(
    [*Primitive*], [*Contract and limits*],
    [R06\ Atomic versioned storage], [A successful expected-version update changes payload and increments version together. A stale expected version fails. Separate cloned counters would not enforce the same shared claim.],
    [R07\ Sealed snapshots], [Restore an authentic saved value. Saving 1 after 0 can still permit restoring 0. Sealing alone proves neither latest-state freshness nor replay-safe recovery.],
    [R08\ Capability channels], [Allocate a fresh FIFO queue; access requires a capability. Grant transfers access to an allocated task. Empty or unauthorized receive returns `none`. See p. #pageof("concurrent").],
    [R09\ Spawn / join], [A fresh child inherits owner and capabilities. The parent can collect a completed result; joining an unfinished child stutters. Child completion needs scheduling progress.],
    [R10\ Service linking], [Replace a high-level call by a lower-level program. The linked execution agrees with the induced service for every client. An independently specified ideal service needs refinement. See p. #pageof("refinement").],
  )
  #boundary[*Pick the needed contract.* A saved payment ledger needs authenticity and freshness. A program using multiple ports needs explicit shared state if operations interact. A task graph needs ownership and scheduling. One primitive rarely supplies every obligation.]
]

#chapter("author", "Practice / 01", "Build a reviewable development", sources: ("docs/reference/PROTOCOL_PIPELINE.md", "docs/DEVELOPMENT.md", "protocols/private-selection.json"))[
  Begin with the question a reviewer should be able to answer. Then define the model, state the exact requirements, and supply proofs. Lean is both the authoring language for the DSL and the language of the propositions.
  #fig(144, [An authoring loop: a failed claim should lead to a counterexample or a deliberate revision.])[
    #node(0, 0, 110, 61, [Model], detail: [state · faults\ views · utilities], kind: "state")
    #node(132, 0, 110, 61, [Protocol], detail: [honest programs\ raw interface])
    #node(264, 0, 110, 61, [Requirements], detail: [named Lean\ propositions])
    #node(396, 0, 109, 61, [Certificate], detail: [proof of every\ requirement])
    #edge(110, 30, 132, 30) #edge(242, 30, 264, 30) #edge(374, 30, 396, 30)
    #tag(0, 105, 505, [Manifest selects declarations → checker validates → review exact scope])
  ]
  == The manifest points to declarations
  #reftable(
    [`module`], [The Lean module containing the selected development.],
    [`bundle`], [A nonempty list of uniquely named requirements.],
    [`certificate`], [A theorem of the exact type `Verification.Certificate bundle`.],
    [`assurance`], [Established contracts, external predicates, and conditional arguments.],
    [`assumption_audit`], [V3 typed dependency and package metadata linked to that assurance.],
  )
  Descriptive `assumptions` prose helps a reader, but it is not the proof-connected policy. Copying a manifest requires replacing the declarations with ones from the new development.

  == Check one development on this shared Linux host
  ```sh
  python3 scripts/resource_limited_run.py -- \
    python3 scripts/dovetail.py check \
    protocols/private-selection.json --strict-assumptions --json
  ```
  The checker builds the selected module, checks declaration types, audits transitive axioms, and replays selected proof bodies and their Dovetail dependencies. Its report identifies the claims and input fingerprint.

  #boundary[*Build discipline.* Run one proof build/check at a time through the limiter. Keep the default 2 GiB budget and never retry unconstrained after a resource failure. Do not edit inputs while a proof command is building them. The PDF build itself does not run Lean.]
]

#chapter("certificate", "Practice / 02", "Read the proposition behind the green result", sources: ("docs/audits/VERIFICATION.md", "docs/reference/ASSUMPTIONS.md", "docs/reference/PROTOCOL_CATALOG.md"))[
  A successful check answers a formal question about specific declarations. To decide whether it answers the design question, inspect the requirement’s execution law, observer, quantifiers, premises, and conclusion.
  #fig(200, [Dependency arrows mean “the argument relies on.” A package groups names; it does not discharge them.])[
    #node(0, 0, 143, 60, [Model certificate], detail: [all listed requirements])
    #node(182, 0, 143, 60, [Conditional claim], detail: [platform conservation])
    #node(364, 0, 141, 60, [Policy decision], detail: [allow or ban premises])
    #node(90, 124, 150, 61, [Atomic durable state], kind: "boundary")
    #node(284, 124, 150, 61, [Collectible escrow], kind: "boundary")
    #edge(227, 60, 165, 124, color: amber) #edge(282, 60, 359, 124, color: amber)
    #edge(435, 60, 435, 103, color: amber, dashed: true)
    #tag(331, 90, 166, [checks named dependencies])
  ]
  #reftable(
    [*Inspect*], [*Ask this precise question*],
    [Execution], [Which service, arena, trace set, or path measure is quantified over? Is it nonempty?],
    [Adversary], [Which identities, raw actions, schedules, information, memory, and joint randomness are allowed?],
    [Observation], [Is the result about one reply, a public transcript, or a coalition’s retained view?],
    [Quantity], [Which utility, resource unit, event, error parameter, and horizon are being bounded?],
    [Premises], [Which facts are proved, which are conditional inputs, and which restrictions are definitions?],
    [Conclusion], [A positive guarantee, an exact-law equality, or a counterexample to a stronger claim?],
  )
  #note[*Evidence status.* `check` includes proof-body replay. `inspect` reports an inspection and omits that replay. Repository validation may use it after a source-identical whole-library replay; a standalone inspection is not interchangeable with a verification.]
]

#chapter("properties-a", "Property reference / P01–P10", "Correctness, information, and coordinated behavior", sources: ("docs/reference/PROPERTY_REFERENCE.md", "Dovetail/Properties/Trace.lean", "Dovetail/GameTheory.lean"))[
  These IDs retain the original guide’s reference scheme. A definition is a target; each protocol needs a proof for its own run family and premises. Symbols are collected on p. #pageof("notation").
  #fig(90, [Use a state predicate, trace relation, or law comparison to match the question.])[
    #node(0, 0, 150, 62, [State], detail: [What holds now?], kind: "state")
    #node(178, 0, 150, 62, [Trace], detail: [What holds across time?])
    #node(355, 0, 150, 62, [Law / utility], detail: [What can be inferred\ or gained?])
  ]
  #reftable(
    [*Property*], [*Exact target and key distinction*],
    [P01 · Safety], [$forall t, I(rho(t))$. For finite probabilistic runs, cover every supported history at every horizon. Initialization plus preservation is the usual proof.],
    [P02 · Liveness], [$exists t, Q(rho(t))$, or a response obligation after each trigger. Fairness and eligibility may be premises; a safety invariant cannot force a step.],
    [P03 · Authentication], [Every keyed commit has a matching earlier running event. Injective authentication also requires distinct witnesses. Bind identities, roles, session, and payload.],
    [P04 · Agreement], [Any two honest decisions at any two times have the same value. Snapshot agreement needs a persistence argument to imply this.],
    [P05 · Atomicity], [Participant effects and commitment are all-or-none at each state; abort excludes them. Resolution and finality remain separate.],
    [P06 · Conservation], [A declared total is preserved, or changes only by specified issuance/burn. Include escrow, fees, and operator balances in the accounting boundary.],
    [P07 · Replay resistance], [Effect events with the same key have equal event indices. Repeated receipts and rejections can still occur.],
    [P08 · Confidentiality], [Related secrets give equal or appropriately close observed laws. Specify the relation, observer, public disclosure, and horizon.],
    [P09 · Byzantine resistance], [For every permitted fault set and every trace under its allowed behavior, the required correctness property holds.],
    [P10 · Coalition resistance], [Name the target: no all-strict gain, no Pareto gain, or no aggregate gain. State memory, information, transfers, and which randomness is averaged.],
  )
]

#chapter("properties-b", "Property reference / P11–P20", "Value, representation, evidence, and implementation", sources: ("docs/reference/PROPERTY_REFERENCE.md", "Dovetail/Protocol/Refinement.lean"))[
  Mechanism properties require a utility model; privacy requires an observer; performance requires units. None is implied simply by choosing an API or naming a requirement.
  #fig(86, [The same implementation can satisfy one target and violate another.])[
    #node(0, 0, 150, 59, [Truthful alone], detail: [may still permit collusion])
    #node(178, 0, 150, 59, [Fair allocation], detail: [may reward misreports])
    #node(355, 0, 150, 59, [Authentic snapshot], detail: [may still be stale], kind: "boundary")
  ]
  #reftable(
    [*Property*], [*Exact target and key distinction*],
    [P11 · Incentives], [Nash fixes others at the proposed profile; dominance quantifies over their profiles. DSIC makes truth dominant in a direct mechanism. Specify the deviation space.],
    [P12 · Differential privacy], [For adjacent x,y and every output event B, $L(x)[B]<=e^epsilon L(y)[B]+delta$, with $epsilon>=0$. Reverse direction needs swapped adjacency.],
    [P13 · Finality], [A finalized value for an identified item remains finalized at all later times. Persistence by itself does not exclude conflicting decisions elsewhere.],
    [P14 · Availability], [Each identified eligible request leads to its matching completion. A bound needs `Within k` or an explicit timed contract.],
    [P15 · Participation / IR], [Truthful or equilibrium payoff is at least the explicit outside option. Fees, collateral costs, and delay can change the inequality.],
    [P16 · Welfare], [The chosen outcome maximizes total reported value over the declared feasible menu. An approximate or restricted optimizer proves a different statement.],
    [P17 · Representation], [FJR: every proportionally affordable cohesive group has some member meeting its utility threshold. This is a fixed-report fairness claim, not coalition strategyproofness.],
    [P18 · Accountability], [Sound blame from every available piece of evidence, plus eventual blaming evidence after a violation, over a nonempty run family. Causality is separate.],
    [P19 · Resource bounds], [A bound on a named cost projection: calls, messages, steps, or timed quantities. State which work is excluded and whether the bound is worst-case or probabilistic.],
    [P20 · Refinement], [Concrete behavior projects to the specified abstract behavior for every allowed client. Exact full-law equality also preserves views obtained through the same projection.],
  )
]

#chapter("notation", "Reference / notation and vocabulary", "Translate the symbols back into executions", sources: ("Dovetail/Core.lean", "docs/reference/FORMALIZATION.md", "Dovetail/InfiniteEvents.lean"))[
  Symbols are local to their definition. A prime denotes a new value. A subscript selects a player or time. In privacy, $x~y$ names a relation; in $x~p$ it denotes sampling when p is a law.
  #reftable(
    [*Notation*], [*Read it as*],
    [$s in S$; $s'$], [A state in the state space; the next or another state.],
    [$h$; $rho(t)$], [A finite history; state t on an execution trace.],
    [$theta_i$; $a_i$; $m_i$], [Participant i’s private input, action, and retained memory.],
    [$o_i (h)$; $sigma_i$; $eta$], [Participant view; strategy; environment policy.],
    [$forall$; $exists$; $=>$], [For every; there exists; implies. Quantifier order matters.],
    [$X subset.eq Y$; $X inter Y$], [Subset; intersection. $|X|$ counts elements of a finite set.],
    [$p:"PMF"(X)$; $p[B]$], [A discrete outcome law; its probability of event B.],
    [$delta_x$; $"supp"(p)$], [Always return x; outcomes with nonzero mass.],
    [`map` / `bind`], [Transform one sampled outcome / sample and then continue with another law.],
    [$⟦P⟧_s$; $"Run"(P)$], [Program’s state/result law from s; from the initial law.],
    [$U_i$; $epsilon$; $delta$], [A defined utility; error/privacy parameters whose meaning is stated locally.],
    [$arg max_(a in F) f(a)$], [The maximizing outcomes in the feasible set; a rule is needed to select among ties.],
  )
  #fig(103, [Finite endpoint laws and the law of whole infinite paths are different objects.])[
    #node(0, 4, 160, 61, [Finite runs Rₜ], detail: [for each finite horizon])
    #node(215, 4, 290, 61, [Infinite path measure], detail: [requires construction and prefix agreement])
    #edge(160, 34, 215, 34)
  ]
  #boundary[*An “ever” event needs care.* With an absorbing predicate, finite endpoint probabilities equal finite hitting probabilities. The infinite-event bridge can then bound eventual hitting. Without absorption, a small probability at each time need not bound the probability of ever visiting the event.]
]

#chapter("api", "Reference / DSL and semantics", "Choose the execution model your claim needs", sources: ("docs/reference/DSL_REFERENCE.md", "docs/reference/MODULE_INDEX.md"))[
  These layers provide different operational models. The arrows below mark named mathematical connections; the library does not claim one universal compiler connecting every layer to a distributed implementation.
  #fig(157, [Use proved bridges where available; state new bridge obligations for new combinations.])[
    #node(0, 0, 143, 59, [Program], detail: [terminating client tree])
    #node(0, 97, 143, 49, [Service PMF], kind: "state")
    #edge(71, 59, 71, 97) #tag(80, 65, 62, [eval])
    #node(183, 0, 143, 59, [Process], detail: [repeated activations])
    #node(183, 97, 143, 49, [Controller law], kind: "state")
    #edge(254, 59, 254, 97) #tag(260, 65, 65, [compile])
    #node(366, 0, 139, 59, [Concurrent / Async], detail: [explicit small steps])
    #node(366, 97, 139, 49, [Scheduled runs], kind: "state")
    #edge(435, 59, 435, 97)
  ]
  #reftable(
    [*API / module*], [*Use it for*],
    [`Interface`\ `Service`\ `Program`], [Typed stateful calls with adaptive continuations. `eval` starts at a supplied state; `run` samples initialization; `observe` applies a view.],
    [`Program.bind`\ `link` / `run_link`], [Sequential composition and implementing high-level requests with low-level programs.],
    [`Service.parallel`], [Disjoint ports with product state and independent initialization. Shared storage must be represented explicitly.],
    [`Local` / `Process`], [Observe, sample, emit, or wait during an activation; retain private memory. `Processes.execution_agreement` connects to controller execution.],
    [`Concurrent.Code`], [Tasks, ownership, capabilities, FIFO channels, spawn/join, and loops under explicit schedules.],
    [`Protocol.Async`], [Labeled asynchronous executions and fairness contracts for delivery and processing.],
    [`Arena` / controllers], [Participant and environment interaction laws; private types and views; coalitions with joint actions and memory.],
    [`ServiceRefinement`], [Initial-law and per-call simulation under a state projection, lifted to every client’s state/result law.],
  )
]

#chapter("recipes", "Reference / proof patterns", "Prove the claim; try to break its stronger cousin", sources: ("Dovetail/Protocol/Invariant.lean", "Dovetail/Protocol/Refinement.lean", "docs/audits/VERIFICATION.md"))[
  A small set of proof patterns recurs throughout the repository. Select the pattern from the shape of the claim, then construct a boundary example to check that the English description is not stronger than the proposition.
  #fig(120, [A boundary witness explains exactly why an extra premise or weaker conclusion is needed.])[
    #node(0, 0, 144, 66, [Desired claim])
    #node(182, 0, 143, 66, [Proof obligations], detail: [local rules + quantifiers])
    #node(365, 0, 140, 66, [Stress the boundary], detail: [remove one condition], kind: "boundary")
    #edge(144, 33, 182, 33) #edge(325, 33, 365, 33)
    #tag(0, 92, 505, [A failing example is useful evidence about scope, not a successful stronger theorem.])
  ]
  #reftable(
    [*Pattern*], [*Local obligation → global result → revealing boundary*],
    [Invariant], [Initial truth + each supported step preserves I → every run prefix satisfies I. Start with the wrong total to show why initialization matters.],
    [Monotone memory], [Successful keys only grow → delayed replay is ignored. Restore an old authentic key set to expose the freshness obligation.],
    [Progress], [Enabled useful work + fairness + a decreasing measure → eventual completion. Starve the process to separate safety from progress.],
    [Quorum intersection], [Two qualifying sets share an honest non-equivocator → conflicting support is impossible. Count duplicate packets as votes to see why distinct identities matter.],
    [Distribution comparison], [Relate complete observed laws at each actual step → transcript privacy. Publish the sampler’s ticket total to expose an observation leak.],
    [Incentive inequality], [Rewrite true utility; hold others’ reports fixed; show truth maximizes it. Add a coalition or a fee to test stronger claims.],
    [Refinement], [Project initial states and each call law → all-client agreement. Add an unmodeled timing channel or interleaving to test the interface boundary.],
  )
  #note[*Production status.* Every production module must be imported by `Dovetail.lean` and pass the axiom audit. Unverified work under `experiments/` supplies no production theorem or proof count. This guide adds exposition and diagrams, not new protocol certificates.]
]

#chapter("sources", "Reference / source map and reading paths", "Go from the picture to the exact theorem", sources: ("docs/README.md", "VALIDATION.md"))[
  This guide follows the example-led mathematical introduction’s terminology and reference IDs. The source links in every footer point to the repository snapshot #text(font: "DejaVu Sans Mono", size: 9pt)[ff6631dfc86b]. Definitions and theorem statements are the authoritative claims.

  == Read the foundations
  #reftable(
    [Introduction], [#src("docs/guides/GETTING_STARTED.md", title: "Getting started") · #src("docs/guides/RETRY_PAYMENT_WALKTHROUGH.md", title: "Retrying-payment walkthrough") · #src("docs/examples/RetryPayment.lean", title: "complete checked teaching source")],
    [Models], [#src("docs/reference/FORMALIZATION.md", title: "Formalization") · #src("Dovetail/Core.lean", title: "Arena semantics") · #src("docs/reference/DSL_REFERENCE.md", title: "DSL reference")],
    [Properties], [#src("docs/reference/PROPERTY_REFERENCE.md", title: "Property reference") · #src("Dovetail/Properties/Trace.lean", title: "Trace predicates") · #src("Dovetail/Properties/Privacy.lean", title: "Privacy predicates") · #src("Dovetail/GameTheory.lean", title: "Incentives and coalitions")],
    [Proof boundaries], [#src("docs/reference/ASSUMPTIONS.md", title: "Assumptions and packages") · #src("docs/audits/VERIFICATION.md", title: "Verification") · #src("docs/audits/READINESS.md", title: "Readiness and remaining obligations")],
  )

  == Follow a worked development
  #reftable(
    [Mechanisms], [#src("docs/guides/COMBINATORIAL_AUCTION.md", title: "Combinatorial allocation") · #src("docs/guides/SHARED_INFRASTRUCTURE.md", title: "Shared infrastructure") · #src("docs/guides/AUCTION_PIPELINE.md", title: "Sealed auction and assurance")],
    [Privacy / agreement], [#src("docs/guides/PRIVATE_SELECTION.md", title: "Private selection") · #src("docs/guides/RELIABLE_BROADCAST.md", title: "Reliable broadcast")],
    [Institutions / finance], [#src("docs/research/PARTICIPATORY_BUDGETING.md", title: "Public budgeting") · #src("docs/bitcoin/BITCOIN.md", title: "Bitcoin") · #src("docs/guides/STABLECOINS.md", title: "Stablecoins")],
    [More examples], [#src("docs/guides/USE_CASES.md", title: "Thirteen use cases") · #src("docs/guides/STRESS_TESTS.md", title: "Stress tests") · #src("docs/research/FRAGMENT_FUNDING.md", title: "Fragment funding") · #src("docs/research/MULTI_UNIT_AUCTIONS.md", title: "Multi-unit research boundaries")],
  )

  == Find every declaration and reproduce the work
  #src("docs/reference/MODULE_INDEX.md", title: "Module index") locates production modules. #src("docs/reference/PROTOCOL_CATALOG.md", title: "Protocol catalog") lists certified requirement names. #src("docs/reference/PROTOCOL_PIPELINE.md", title: "Authoring pipeline") and #src("docs/DEVELOPMENT.md", title: "Development instructions") describe checking and contribution.

  The editable source is `presentations/dovetail-illustrated-guide.typ`, with native drawing helpers in `illustrated-theme.typ`. Run `python3 scripts/build_illustrated_guide.py`; add `--check` to compare a deterministic rebuild or `--render DIR` to inspect the pages. No network assets or external Typst packages are used.

  #small[*Further depth.* The original 88-page #src("presentations/dovetail-mathematical-reference.pdf", title: "Dovetail by example") develops individual entries and weaker alternatives at greater length. The #src("presentations/dovetail-introduction.pdf", title: "technical introduction") includes complete Lean proofs. Preserve the #src("docs/ORIGINAL_FORMALIZATION.md", title: "original formalization") as the design reference.]
]
