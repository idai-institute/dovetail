#import "theme.typ": *
#set document(title: "Dovetail: formalization, DSL and a worked proof",
  author: "Dovetail project", date: datetime(year: 2026, month: 9, day: 21),
  description: "A technical walkthrough of protocol semantics, an atomic transfer example, and its Lean proofs.")

#slide("Dovetail: formalization, DSL and a worked proof",
  section: "Technical introduction · 25–30 minutes",
  source: "Dovetail repository · Lean 4.19.0 · production proof baseline 900b58d")[
  Dovetail is a Lean library for describing protocol executions and stating properties of those executions.
  #v(25pt)
  This presentation covers:
  #v(12pt)
  #set text(size: 21pt)
  1. The mathematical objects and probability notation.
  2. An atomic transfer protocol, expressed mathematically and in the DSL.
  3. A conservation property and its complete Lean proof.
  4. Other property definitions and selected results in the repository.
  #v(22pt)
  #small[The protocol and proofs are written by the author. Dovetail provides the semantic definitions, library lemmas and certificate checker.]
]

#slide("The components of a formal development", section: "01 / Model and notation",
  source: "Dovetail/Core.lean · Protocol/Language.lean · Protocol/Verification.lean")[
  #set text(size: 19pt)
  #table(columns: (190pt, 1fr), inset: 12pt, stroke: 0.5pt + rgb("D4DFDD"),
    [*Component*], [*What the author specifies*],
    [Model], [State, requests or actions, observations, initial conditions and transitions.],
    [Protocol], [Programs for the participants and the service they interact with.],
    [Property], [A Lean proposition about the resulting executions or distributions.],
    [Proof], [A term establishing that proposition from the definitions and stated premises.])
  #v(21pt)
  There are two uses of Lean here: it hosts the protocol DSL and expresses the specifications and proofs.
  #v(13pt)
  #small[Properties are written as Lean `Prop`; there is no separate property parser. A full arena model additionally describes multiple participants and an environment.]
]

#slide("Arena notation: types and their elements", section: "01 / Model and notation",
  source: "Dovetail/Core.lean · Arena, Strategy, Environment")[
  #set text(size: 18pt)
  #table(columns: (220pt, 225pt, 1fr), inset: 9pt, stroke: 0.5pt + rgb("D4DFDD"),
    [*Type or set*], [*Element*], [*Meaning*],
    [$N = {0,dots,n-1}$], [$i in N$], [Fixed participant identities],
    [$S$], [$s in S$], [Global state],
    [$Theta_i$], [$theta_i in Theta_i$], [Participant i's private input or value],
    [$A_i$, $E$], [$a_i in A_i$, $e in E$], [Participant action; environment action],
    [$V_i$, $V_E$], [$o_i (h)$, $o_E (h)$], [Views obtained from the completed history h])
  #v(16pt)
  #small[$theta = (theta_i)_(i in N)$ is a type profile; $a = (a_i)_(i in N)$ is a joint action. A subscript selects a participant. A prime, such as $s'$, denotes a new value.]
  #v(10pt)
  #small[The global history records states, actions and events. Each observation function decides which part an actor can see.]
]

#slide("Probability notation used in the semantics", section: "01 / Model and notation",
  source: "Dovetail/Core.lean · Mathlib/Probability/ProbabilityMassFunction")[
  #set text(size: 18pt)
  #table(columns: (310pt, 1fr), inset: 10pt, stroke: 0.5pt + rgb("D4DFDD"),
    [$p : "PMF"(X)$], [A discrete probability law on outcomes of type X; total mass is 1.],
    [$p(x)$; $x ~ p$], [The probability mass at x; sample x according to p.],
    [$"supp"(p) = {x : p(x) > 0}$], [The outcomes that can occur with nonzero mass.],
    [$delta_x$ / `PMF.pure x`], [The deterministic law that always returns x.],
    [$p."map"(f)$], [Sample x from p and return f(x).],
    [$p."bind"(k)$], [Sample x from p, then sample from the law k(x).])
  #v(16pt)
  $ (p."bind"(k))(y) = sum_x p(x) k(x)(y) $
  #small[Here $k : X -> "PMF"(Y)$ and $y in Y$. The sum may be countable. Later, L(x)[B] denotes the probability of an event B under the law L(x).]
]

#slide("One round and a finite execution", section: "01 / Arena semantics",
  source: "Dovetail/Core.lean · Arena.next, Arena.run · Controllers.lean")[
  #text(size: 18pt)[A strategy $sigma_i$ maps a private input and view to an action law. The environment policy $eta$ maps its view to an environment-action law.]
  #v(13pt)
  $ e ~ eta(o_E (h)), quad a_i ~ sigma_i (theta_i,o_i (h)) $
  $ (s',z) ~ K(s,e,a) $
  #text(size: 18pt)[K is the substrate transition law; z is the emitted event list. Append this round to h to obtain the next history.]
  #v(14pt)
  $ R_0 = mu_0 (theta)."map"("start"), quad
    R_(t+1) = R_t."bind"("next"_(theta,sigma,eta)) $
  #small[$mu_0 (theta)$ is the initial state law. $R_t$ is the distribution of histories after t rounds. The same pre-round history supplies all views.]
  #v(13pt)
  #small[Ordinary participant actions are conditionally independent. A coalition policy instead pools members' information, keeps private memory and samples their actions jointly.]
]

#slide("The DSL interfaces used by the library", section: "02 / A worked protocol",
  source: "Dovetail/Protocol/{Language,Process,Concurrent}.lean · Protocol/Async/Execution.lean")[
  #set text(size: 18pt)
  #table(columns: (205pt, 1fr), inset: 11pt, stroke: 0.5pt + rgb("D4DFDD"),
    [`Interface`], [Request types and the reply type for each request.],
    [`Service` + `Program`], [A stateful service and a client that calls it.],
    [`Local` + `Process`], [A participant activation, observation and retained private memory.],
    [`Concurrent.Code`], [Scheduled tasks, spawn/join, channels and capabilities.],
    [`Async`], [Labeled asynchronous transitions and fairness of delivery/processing.])
  #v(20pt)
  The worked example uses `Service` and `Program`: a client sends transfer requests to a ledger and may repeat a request.
  #v(13pt)
  #small[This is a client/service protocol. It does not require a multi-party incentive game or the arena scheduler to state its safety property.]
]

#slide("Example: transfers between two accounts", section: "02 / Problem and model",
  source: "docs/examples/RetryPayment.lean · State, Request, transfer")[
  A fixed payer transfers funds to a fixed payee. Each request supplies a natural-number key k and amount a.
  #v(19pt)
  $ s = (b_p,b_q,H) $
  #text(size: 19pt)[
    $b_p,b_q in NN$: payer and payee balances.\
    $H$: the finite set of keys for successful requests.\
    Initially: $s_0 = (F,0,emptyset)$, where F is the initial funding.
  ]
  #v(20pt)
  Two properties to examine: the total balance is conserved, and a recorded key cannot cause another transfer.
  #v(18pt)
  #small[Model boundary: each service call is atomic and the ledger is trusted. Authentication, message loss, crashes, fees and physical payment rails are not modeled here.]
]

#slide("The transfer rule in mathematical form", section: "02 / Protocol definition",
  source: "docs/examples/RetryPayment.lean · transfer, handle")[
  Let $T_(k,a)$ be the state change for a payment request:
  #v(10pt)
  $ T_(k,a) (b_p,b_q,H) = cases(
    (b_p-a,b_q+a,H union {k}) & "if" k in.not H and a <= b_p,
    (b_p,b_q,H) & "otherwise".
  ) $
  #v(17pt)
  #text(size: 19pt)[
    A successful request returns `true`. A duplicate or unaffordable request returns `false` and leaves the state unchanged.\
    A balance query returns $(b_p,b_q)$ and also leaves the state unchanged.
  ]
  #v(20pt)
  #small[Here “false” means no new transfer occurred; it does not deny an earlier successful payment. The first successful request records its key, including a zero-amount request.]
]

#slide("The state and request types in Lean", section: "02 / DSL definition",
  source: "docs/examples/RetryPayment.lean · types (all snippets come from the checked file)")[
  #cols([
    #code[#snippet("types")]
  ], [
    #text(size: 19pt)[
      `Nat` is the type of natural numbers.\
      `Finset Nat` represents the finite key set H.\
      `State` groups the three state fields.\
      `Request` has two constructors.\
      `Reply` depends on the request: a Boolean for payment; a pair of balances for a query.
    ]
    #v(20pt)
    #small[These are ordinary Lean declarations used by Dovetail's `Interface` API.]
  ])
]

#slide("The transfer rule in Lean", section: "02 / DSL definition",
  source: "docs/examples/RetryPayment.lean · transfer")[
  #code[#snippet("transfer")]
  #v(20pt)
  #text(size: 19pt)[
    The result is a pair: updated `State` and a Boolean reply.\
    `key ∈ s.seen` is the duplicate check.\
    `amount ≤ s.payer` prevents natural-number subtraction from overdrawing the account.\
    `insert key s.seen` records a successful request.
  ]
  #v(18pt)
  #small[Every branch corresponds to the preceding mathematical rule. Rejection is part of the service definition, so it applies to arbitrary clients.]
]

#slide("Interpreting the interface as a service", section: "02 / DSL definition",
  source: "docs/examples/RetryPayment.lean · handle, service")[
  #code[#snippet("service")]
  #v(20pt)
  #text(size: 19pt)[
    `handle` gives a state and the correctly typed reply for each request.\
    `PMF.pure` embeds this deterministic operation into the probabilistic service API.\
    `funds` selects the initial balance; it is not a limit checked anew on each call.
  ]
]

#slide("A client that repeats a payment request", section: "02 / A concrete execution",
  source: "docs/examples/RetryPayment.lean · retry, retry_balances")[
  #code[#snippet("retry-program")]
  #v(13pt)
  #text(size: 18pt)[The `_` continuations ignore both Boolean replies. With F = 10, key = 7 and amount = 3:]
  #v(9pt)
  #table(columns: (1fr, 1fr, 1fr), inset: 8pt, stroke: 0.5pt + rgb("D4DFDD"),
    [*Initial state*], [*First payment*], [*Repeated payment*],
    [$(10,0,emptyset)$], [$(7,3,{7})$; reply true], [$(7,3,{7})$; reply false])
  #v(13pt)
  #code[#snippet("retry-result")]
  #v(8pt)
  #small[`Prod.snd` projects the client's returned balances from the full final-state/result pair. The theorem computes this one client's exact law.]
]

#slide("Evaluation of an arbitrary client", section: "02 / Connecting syntax to executions",
  source: "Dovetail/Protocol/Language.lean · Program.eval, Program.run")[
  #text(size: 18pt)[A program P returns a value of type X. Write $⟦ P ⟧_s$ for its law on final-state/result pairs $(s',x)$. A continuation k chooses the next program.]
  #v(10pt)
  $ ⟦ "pure"(x) ⟧_s = delta_((s,x)) $
  $ ⟦ "call"(c,k) ⟧_s = "invoke"(c,s)."bind"(
    (s',r) arrow.r ⟦ k(r) ⟧_(s')) $
  $ ⟦ "sample"(q,k) ⟧_s = q."bind"(z arrow.r ⟦ k(z) ⟧_s) $
  #v(14pt)
  #text(size: 18pt)[In the call equation, c is a request and r its reply. In the sample equation, q is a law on a finite type. `run` first samples the service's initial state, then uses this evaluator.]
  #v(12pt)
  #small[The example's properties refer to this interpreter. `Program` describes terminating interaction trees; recurring protocols use the process or trace APIs.]
]

#slide("Formalizing conservation: mathematics and Lean", section: "03 / Property definition",
  source: "docs/examples/RetryPayment.lean · total, Conserves")[
  Let $"tot"(s) = b_p+b_q$. The conservation property for P is:
  #v(8pt)
  $ forall F,s,(s',x) in "supp"(⟦ P ⟧_s), quad "tot"(s') = "tot"(s). $
  #text(size: 17pt)[F selects the service's initial law; `eval` below starts from the explicitly supplied s. The statement covers every possible supported result of P.]
  #v(15pt)
  #code[#snippet("property")]
  #v(15pt)
  #small[`Prop` is the specification language. `∀` means “for every”; `out.1` is the final state and `out.2` the client result. X may be any return type.]
]

#slide("Proof for one service operation", section: "03 / Preservation lemma",
  source: "docs/examples/RetryPayment.lean · transfer_conserves, handle_conserves")[
  #text(size: 18pt)[Rejection leaves s unchanged. In the successful case, use the guard $a <= b_p$ and the identity $(b_p-a)+(b_q+a)=b_p+b_q$.]
  #v(12pt)
  #code[#snippet("transfer-proof")]
  #v(12pt)
  #code[#snippet("handle-proof")]
  #v(10pt)
  #small[`by_cases` splits a condition; `simp` rewrites definitions; `omega` proves the natural-number arithmetic. The balance-query case is equality by definition (`rfl`).]
]

#slide("Induction over the client program", section: "03 / Proof structure",
  source: "docs/examples/RetryPayment.lean · every_client_conserves")[
  The induction hypothesis says every continuation conserves the total from every state where that continuation starts.
  #v(18pt)
  #set text(size: 19pt)
  #table(columns: (160pt, 1fr), inset: 13pt, stroke: 0.5pt + rgb("D4DFDD"),
    [*Program case*], [*Reason the property holds*],
    [`pure x`], [The final state is the input state.],
    [`call c next`], [The handler preserves the total; the continuation preserves the handler's resulting total. Equality is transitive.],
    [`sample n q next`], [Every supported outcome comes from a supported continuation branch. That branch satisfies the induction hypothesis.])
  #v(18pt)
  #small[The sample case covers randomized clients without averaging: conservation holds for each supported final outcome, not just in expectation.]
]

#slide("The complete Lean induction proof", section: "03 / Proof of the property",
  source: "docs/examples/RetryPayment.lean · every_client_conserves (complete theorem)")[
  #code[#snippet("client-proof")]
  #v(13pt)
  #small[`ih` is the induction hypothesis. `tail.trans` composes two equalities. `mem_support_bind_iff` supplies the sampled branch z leading to the final outcome.]
]

#slide("Conservation from the declared initial state", section: "03 / From evaluation to a complete run",
  source: "docs/examples/RetryPayment.lean · run_conserves")[
  The initial state is $(F,0,emptyset)$, whose total is F. Applying the preceding theorem gives:
  #v(12pt)
  $ forall P,F,(s',x) in "supp"("run"("service"(F),P)), quad "tot"(s') = F. $
  #v(15pt)
  #code[#snippet("run-proof")]
  #v(22pt)
  #text(size: 19pt)[This applies to every client program, not only `retry 7 3`. The client can choose amounts and keys adaptively from replies and use the DSL's random sampling.]
  #v(14pt)
  #small[All balances are natural numbers. The theorem concerns the modeled two-account total; it does not establish ownership, fairness or eventual completion of a network exchange.]
]

#slide("Duplicate requests: statement and proof", section: "03 / A second property",
  source: "docs/examples/RetryPayment.lean · replay_ignored, transfer_idempotent, delayed_replay_ignored")[
  #text(size: 18pt)[If $k in H$, every request using k leaves the state unchanged. For an immediate repetition, $T_(k,a) (T_(k,a) (s)) = T_(k,a) (s)$.]
  #v(12pt)
  #code[#snippet("replay-proof")]
  #v(14pt)
  #small[The file also proves keys are retained through every DSL client. `delayed_replay_ignored` therefore covers other calls between a successful request and its retry, even if the retry changes the amount.]
]

#slide("Scope of the worked example", section: "03 / Interpreting the theorems",
  source: "docs/examples/RetryPayment.lean · docs/guides/RETRY_PAYMENT_WALKTHROUGH.md")[
  #set text(size: 19pt)
  #table(columns: (180pt, 1fr), inset: 12pt, stroke: 0.5pt + rgb("D4DFDD"),
    [*Quantified over*], [Every initial funding, every client return type, every terminating DSL client and every supported final outcome.],
    [*Modeled operations*], [Atomic payment attempts and balance queries between two fixed accounts.],
    [*Proved*], [Conservation of the account total; immediate and delayed duplicate requests have no new effect after a key is recorded.],
    [*Outside the model*], [Authentication, crash durability, concurrent non-atomic storage, privacy, transaction fees and network progress.])
  #v(20pt)
  #code[```sh
lake env lean docs/examples/RetryPayment.lean
```]
  #v(12pt)
  #small[The source prints proof dependencies as well as checking the theorems. No correctness property is introduced as a new axiom.]
]

#slide("Trace properties: safety, agreement and response", section: "04 / Other property definitions",
  source: "Dovetail/Temporal.lean · Properties/Trace.lean")[
  #text(size: 18pt)[A trace is $rho : NN -> S$; $rho(t)$ is the state at time t. Let $cal(R)$ be the chosen execution set and H the honest identities.]
  #v(13pt)
  #set text(size: 18pt)
  #table(columns: (145pt, 1fr), inset: 12pt, stroke: 0.5pt + rgb("D4DFDD"),
    [Safety], [$forall rho in cal(R), forall t, I(rho(t))$ #linebreak() I is a state predicate.],
    [Agreement], [$d(rho(t),i)="some"(x) and d(rho(u),j)="some"(y) ==> x=y$ #linebreak() For every trace, honest i,j, times t,u and decided values x,y.],
    [Response], [$forall t, P(rho(t)) ==> exists u >= t, Q(rho(u))$ #linebreak() Every trigger P is eventually followed by a response Q.])
  #v(15pt)
  #small[For liveness, the allowed trace set often includes fairness conditions. An eventual response does not supply a fixed deadline; bounded response additionally requires u ≤ t+k.]
]

#slide("Privacy: the observer and the comparison relation", section: "04 / Other property definitions",
  source: "Dovetail/Properties/Privacy.lean · PerfectPrivacy, DifferentialPrivacy")[
  #text(size: 18pt)[Let L(x) be the observer's output distribution on input x. For a set B of observable outputs, L(x)[B] is its probability.]
  #v(14pt)
  #card("Perfect privacy", [
    $ x ~ y ==> L(x)=L(y) $
    The relation x ∼ y says which inputs have the same permitted public information.
  ])
  #v(15pt)
  #card("Differential privacy", [
    $ L(x)[B] <= exp(epsilon) L(y)[B] + delta $
    For every adjacent x,y and every event B; ε ≥ 0 and δ ≥ 0.
  ])
  #v(13pt)
  #small[Adjacency specifies a protected input change, such as replacing one record. ε is the multiplicative privacy parameter; δ is additive slack. Transcript, memory and timing coverage depend on the chosen observer.]
]

#slide("Incentives: profiles, deviations and coalitions", section: "04 / Other property definitions",
  source: "Dovetail/GameTheory.lean · EpsilonNash, ParetoCoalitionResistant, CoalitionModel")[
  #text(size: 18pt)[A strategy profile $sigma=(sigma_i)_i$ contains one strategy per participant. $U_i (sigma)$ is i's expected utility under that profile.]
  #v(12pt)
  $ forall i,tau_i, U_i (sigma[i <- tau_i]) <= U_i (sigma) + epsilon $
  #text(size: 18pt)[This is ε-Nash (ε ≥ 0). The replacement notation changes only i's strategy to an alternative $tau_i$; exact Nash sets ε = 0.]
  #v(18pt)
  #text(size: 18pt)[For a coalition C, write $U'_i$ for utility after a joint deviation. No Pareto gain means no allowed deviation satisfies:]
  $ (forall i in C, U'_i >= U_i) and (exists i in C, U'_i > U_i). $
  #v(14pt)
  #small[For stateful coalition theorems, the deviations can be joint randomized controllers. Type profiles, outsider behavior, utility definitions and the order of taking expectations must be specified.]
]

#slide("Repository example: asynchronous reliable broadcast", section: "05 / Selected existing developments",
  source: "Dovetail/Consensus/ReliableBroadcast/{Model,Specification,Liveness,Guarantees}.lean")[
  #text(size: 19pt)[There are n authenticated identities, at most f of them faulty, with 3f < n. A designated source proposes a value satisfying a shared validity predicate.]
  #v(18pt)
  #cols([
    #card("Protocol thresholds", [
      ECHO an admissible source value.\
      Send READY after n−f ECHOs or f+1 READYs.\
      Deliver after 2f+1 READYs.
    ])
  ], [
    #card("Propositions proved", [
      Cross-time agreement and finality.\
      Delivered values have valid source provenance.\
      Under fairness: honest-source validity and totality.
    ])
  ])
  #v(17pt)
  #small[Validity: a valid honest-source input eventually reaches every honest party. Totality: if one honest party delivers, all eventually do. Progress assumes honest-link and processing fairness; a faulty source may stay silent.]
]

#slide("Repository example: combinatorial allocation", section: "05 / Selected existing developments",
  source: "Dovetail/Mechanisms/Combinatorial/{Allocation,VCG,Protocol,Scenarios}.lean")[
  #text(size: 18pt)[Let $cal(A)$ be a fixed public set of feasible allocations, $b_i (a)$ participant i's reported value for a, and $v_i (a)$ its true value.]
  $ a^* in arg max_(a in cal(A)) sum_i b_i (a), quad
    p_i = max_(a in cal(A)) sum_(j != i) b_j (a) - sum_(j != i) b_j (a^*) $
  #text(size: 18pt)[The client utility is $v_i (a^*)-p_i$. Exact optimization and these pivot payments give dominant-strategy incentive compatibility (DSIC):]
  $ u_i (v_i,M(v_i,b_(-i))) >= u_i (v_i,M(b'_i,b_(-i))). $
  #v(12pt)
  #small[M denotes the allocation/payment mechanism; b₋ᵢ are other reports and b′ᵢ any unilateral alternative. The inequality holds for every such choice.]
  #v(14pt)
  #small[Also proved: feasibility, full-menu welfare optimality, nonnegative charges, IR for nonnegative values, and bounded operational escrow results. Fixed identities and quasilinear utilities are assumed. Coalition attacks are exhibited; the reference optimizer is exhaustive.]
]

#slide("Repository example: budgeted private selection", section: "05 / Selected existing developments",
  source: "Dovetail/Privacy/PrivateSelection/{Queries,Rational,Protocol}.lean · Protocol/PrivateService.lean")[
  #text(size: 18pt)[For a fixed-size database D and a finite nonempty candidate set A, $s_D (a)$ counts records satisfying a. Replacing one record changes each score by at most 1. For rational β ≥ 1, define the answer law L(D):]
  $ L(D)(a) = frac(beta^(s_D (a)), sum_(z in A) beta^(s_D (z))). $
  #v(13pt)
  #text(size: 19pt)[The single-answer law is (2 ln β, 0)-differentially private under whole-record replacement. Integer-weight sampling implements this law exactly.]
  #v(18pt)
  #card("Adaptive service theorem", [
    With B answer tokens, every terminating randomized DSL client has a (2B ln β, 0)-DP public execution law.
  ])
  #v(15pt)
  #small[The law includes queries, replies, refusals, remaining budget and the client result. The same client is used on neighboring inputs. The database is private to the service; timing and extra database access are outside this observer.]
]

#slide("Repository example: shared infrastructure funding", section: "05 / Selected existing developments",
  source: "Dovetail/Mechanisms/CostSharing/{Core,Resources,Coalitions,Protocol}.lean")[
  #text(size: 18pt)[Resource r has public cost cᵣ ≥ 0 and public user set Nᵣ. Participant i has private value vᵢ for its entire bundle. For the served set S, charge each served i:]
  $ chi_i (S) = sum_(r : i in N_r) frac(c_r, abs(S inter N_r)). $
  #text(size: 18pt)[Start with everyone, remove those whose reported value is below their charge, and repeat. The algorithm terminates and recovers the activated resources' exact cost.]
  #v(18pt)
  #card("Coalition result", [
    At each fixed true value profile, no joint randomized private-memory attack can weakly improve every member's expected utility and strictly improve one member's utility.
  ])
  #v(13pt)
  #small[Outsiders are truthful; utilities exclude fees and side transfers. For coalitions contained in the truthful served set, a stronger theorem allows balanced internal transfers. Unserved-recruit bribes and agreements before types are drawn have checked counterexamples.]
]

#slide("Certificates and assumptions", section: "06 / Checking a development",
  source: "Dovetail/Protocol/{Verification,Assurance,Assumptions}.lean · scripts/dovetail.py")[
  #text(size: 19pt)[A bundle B contains a model and a list of named requirements. Each requirement r has a Lean proposition `r.statement`.]
  $ "Certificate"(B) equiv forall r in B."requirements", r."statement". $
  #v(17pt)
  #set text(size: 18pt)
  #table(columns: (185pt, 1fr), inset: 11pt, stroke: 0.5pt + rgb("D4DFDD"),
    [Proof dependencies], [The audit permits `propext`, `Classical.choice` and `Quot.sound`; extra logical axioms and unfinished proofs are rejected.],
    [Model premises], [Named predicates such as authentication or fairness. Packages group them; policies permit or ban declared dependencies.],
    [Semantic review], [Check that the model, property and premises express the intended system. Allowing a premise does not establish it.])
  #v(16pt)
  #small[The transfer example is checked directly as a service theorem. Full protocol manifests additionally attach propositions to a model and check the selected certificate.]
]

#slide("Source files and commands", section: "Appendix / Reference",
  source: "presentations/dovetail-introduction.typ · presentations/NOTES.md · presentations/README.md")[
  #code[```sh
# Check the complete worked protocol and all its proofs
lake env lean docs/examples/RetryPayment.lean

# Check an existing protocol certificate
python3 scripts/dovetail.py check protocols/shared-infrastructure.json
```]
  #v(18pt)
  #set text(size: 17pt)
  #table(columns: (230pt, 1fr), inset: 10pt, stroke: 0.5pt + rgb("D4DFDD"),
    [Worked transfer example], [`docs/guides/RETRY_PAYMENT_WALKTHROUGH.md`],
    [Model, DSL, property definitions], [`docs/reference/FORMALIZATION.md` · `DSL_REFERENCE.md` · `PROPERTY_REFERENCE.md`],
    [All source modules and requirements], [`docs/reference/MODULE_INDEX.md` · `PROTOCOL_CATALOG.md`],
    [Assumptions and limitations], [`docs/reference/ASSUMPTIONS.md` · `audits/READINESS.md`])
  #v(13pt)
  #small[The slides import the transfer definitions and proofs from the Lean file. Detailed speaker notes explain the notation, proof cases and scope of each example.]
]
