#import "theme.typ": *
#set document(title: "Dovetail — Protocols, semantics, proofs",
  author: "Dovetail project", date: datetime(year: 2026, month: 9, day: 21),
  description: "A technical introduction to the formalization, DSL, and verified protocols.")

#slide("Dovetail", section: "Protocols · semantics · proofs",
  source: "Repository: dovetail · Lean 4.19.0 · proof baseline 900b58d · 21 September 2026")[
  #text(size: 37pt, weight: "bold")[Define a protocol.\
  Make its guarantees precise.\
  Prove them against its executions.]
  #v(20pt)
  #text(size: 21pt, fill: muted)[An introduction to the formalization and DSL,\
  with verified distributed, economic and privacy protocols.]
  #v(23pt)
  #grid(columns: (1fr, 1fr, 1fr), gutter: 18pt,
    card("197", [production Lean modules]),
    card("21", [certified manifests]),
    card("302", [named requirement checks]))
]

#slide("The object of verification is a precise model", section: "01 / The basic idea",
  source: "docs/ORIGINAL_FORMALIZATION.md · Dovetail/Protocol/Verification.lean")[
  #grid(columns: (1fr, 28pt, 1fr, 28pt, 1fr), align: horizon,
    card("Describe", [State, transitions, observations, honest code, adversaries.]),
    [#align(center)[$arrow.r$]],
    card("Specify", [Safety, privacy, incentives, progress, resources.]),
    [#align(center)[$arrow.r$]],
    card("Prove", [Lean evidence for the exact propositions in a bundle.]))
  #v(24pt)
  #callout[*The author or agent supplies the protocol and proofs.* Dovetail supplies semantics, reusable proof rules and certificate checking.]
  #v(12pt)
  #small[A theorem applies to the modeled world. A deployed system additionally needs evidence that it realizes that world.]
]

#slide("An arena separates behavior from information", section: "01 / The formalization",
  source: "Dovetail/Core.lean · Arena, Strategy, Environment")[
  #cols([
    #card("The world", [
      $S$: global state\
      $A_i$: action of participant $i$\
      $E$: environment action\
      $K$: probabilistic transition
    ])
  ], [
    #card("What actors know", [
      $theta_i$: private type or input\
      $h$: completed execution history\
      $o_i (h)$: participant's view\
      $o_E (h)$: environment's view
    ])
  ])
  #v(19pt)
  $ sigma_i : Theta_i times V_i -> "PMF"(A_i) quad
    eta : V_E -> "PMF"(E) $
  #small[PMF = probability mass function. A strategy receives its private input and declared view, not unrestricted access to global state.]
]

#slide("One round determines the execution law", section: "01 / Probability and time",
  source: "Dovetail/Core.lean · Arena.next, Arena.run")[
  #grid(columns: (1fr, 1fr, 1.25fr), gutter: 18pt,
    card("1 / Environment", [$e ~ eta(o_E (h))$]),
    card("2 / Participants", [$a_i ~ sigma_i (theta_i,o_i (h))$]),
    card("3 / Substrate", [$(s',z) ~ K(s,e,a)$ #linebreak() Append state and events.]))
  #v(18pt)
  $ R_0 = mu_0 (theta)."map"("start") $
  $ R_(t+1) = R_t."bind"("next"_(theta,sigma,eta)) $
  #v(8pt)
  #callout[All actors read the same pre-round history. Participant actions are sampled independently conditional on that history; correlation needs an explicit shared signal or coalition controller.]
]

#slide("A coalition can pool information and remember", section: "01 / The adversary",
  source: "Dovetail/Controllers.lean · Controller, CoalitionPolicy, runCoalition, coalitionView")[
  #cols([
    #card("Ordinary controller", [
      Own type + own view + private memory\
      $arrow.r$ action + updated memory.
    ])
    #v(14pt)
    #small[Inactive controllers retain memory. Honest behavior is one possible controller.]
  ], [
    #card("Coalition policy", [
      Members' types + pooled views + shared memory\
      $arrow.r$ joint actions + updated memory.
    ])
    #v(14pt)
    #small[Joint sampling admits correlated, randomized, adaptive attacks.]
  ])
  #v(19pt)
  #callout[State, execution history and adversary observation are different objects. A confidentiality theorem must specify exactly which observation law is compared.]
]

#slide("The DSL has several semantic levels", section: "02 / Writing protocols",
  source: "Dovetail/Protocol/{Language,Process,Concurrent}.lean · Protocol/Async/Execution.lean")[
  #set text(size: 18pt)
  #table(columns: (180pt, 1fr, 1fr), inset: 10pt, stroke: 0.5pt + rgb("D4DFDD"),
    fill: (x,y) => if y == 0 { pale },
    [*Level*], [*Describe*], [*Use when*],
    [`Program` + `Service`], [Typed calls and persistent service state], [A client interacts with an API],
    [`Local` + `Process`], [An activation and private memory], [Independent parties resume over time],
    [`Concurrent.Code`], [Tasks, channels, capabilities, schedules], [Ownership and interleaving matter],
    [`Async`], [Labeled transitions and fair infinite runs], [Delivery and processing can be delayed])
  #v(17pt)
  #small[These are Lean embeddings with specific connection theorems. There is no universal compiler from every layer to a physical distributed implementation.]
]

#slide("Typed requests, stateful enforcement", section: "02 / A complete small example",
  source: "docs/examples/Quota.lean · checked tutorial; snippets imported from the actual Lean file")[
  #cols([
    #code[#snippet("interface")]
    #v(10pt)
    #small[Reply types depend on requests: Boolean admission versus a numeric query.]
  ], [
    #code[#snippet("service")]
    #v(10pt)
    #small[The service starts with two units. A claim at zero is explicitly rejected.]
  ])
  #v(15pt)
  #callout[Request syntax does not establish authorization. Restrictions must be enforced by the service against every caller.]
]

#slide("Programs have an exact probabilistic meaning", section: "02 / The interpreter",
  source: "Dovetail/Protocol/Language.lean · Program, eval, run, observe")[
  #set text(size: 18pt)
  #cols([
    #card("Three constructors", [
      `pure x` — return a result\
      `call c k` — call, then continue\
      `sample n p k` — finite random choice
    ])
  ], [
    #card("The result law", [
      $⟦ P ⟧_s : "PMF"(S times X)$\
      Final service state is retained.\
      Observation is an explicit map.
    ])
  ])
  #v(17pt)
  $ ⟦ "call"(c,k) ⟧_s = "invoke"(c,s)."bind"(
     (s',r) arrow.r ⟦ k(r) ⟧_(s')) $
  #v(12pt)
  #small[Programs are terminating interaction trees. Infinite reply domains mean termination alone does not supply a uniform call bound. Semantic PMFs need not have an efficient executable sampler.]
]

#slide("The tutorial proves more than one successful run", section: "02 / Code and proof",
  source: "docs/examples/Quota.lean · client_result, exhausted, quota_never_increases")[
  #code[#snippet("client")]
  #v(15pt)
  #cols([
    #card("Exact result", [Two successful claims leave state $0$ and return the remaining quota $0$.])
  ], [
    #card("Universal safety", [For every client $P$ and supported result $(s',x)$, $s' <= s$. Randomized clients are included.])
  ])
  #v(9pt)
  #small[Checked with: `lake env lean docs/examples/Quota.lean`]
]

#slide("Composition preserves the law being proved", section: "02 / Reuse without changing semantics",
  source: "Dovetail/Protocol/Language.lean · run_link, parallel_preserves · Protocol/Process.lean · execution_agreement")[
  #card("Replace a high-level call with an implementation", [
    $ "run"(S,"link"(P,c)) = "run"("implemented"(S,c),P) $
    The equality includes both final state and result, for every client $P$.
  ])
  #v(18pt)
  #cols([
    #card("Disjoint services", [Product state and local invariant proofs support arbitrary interleaved calls. Shared state must be explicit.])
  ], [
    #card("Participant programs", [Local process execution agrees exactly with its compiled private-memory controller semantics.])
  ])
]

#slide("Concurrency includes authority, not just identifiers", section: "02 / Beyond a sequential client",
  source: "Dovetail/Protocol/Concurrent.lean · ConcurrentSafety.lean · protocols/concurrent-mailbox.json")[
  #cols([
    #card("Implemented operations", [
      Spawn / join child tasks\
      Allocate / grant channel capabilities\
      Send / receive FIFO messages\
      Yield / iterate / call / random
    ])
  ], [
    #card("Enforced semantics", [
      Owned-task scheduling\
      Fresh allocation and inherited rights\
      Capability checks on channels\
      Blocking join for a live unfinished child
    ])
  ])
  #v(18pt)
  #caution[Dynamic tasks do not create new economic principals. Guessing a channel number grants no capability. An empty receive returns `none`; it does not block.]
]

#slide("Safety and agreement are universal statements", section: "03 / What properties mean",
  source: "Dovetail/Properties/Trace.lean · Safety, Agreement · Protocol/Verification.lean · Model.Safety")[
  #card("Safety", [
    $ forall rho in R, forall t, I(rho(t)) $
    The invariant holds throughout every permitted execution.
  ])
  #v(14pt)
  #card("Cross-time agreement", [
    $ d(rho(t),i) = "some"(x) and d(rho(u),j) = "some"(y) ==> x = y $
    For every execution, honest $i,j$, and times $t,u$.
  ])
  #v(13pt)
  #small[The finite arena safety adapter quantifies over all types, profiles, allowed environments, horizons and supported histories. Agreement does not imply that a decision ever occurs.]
]

#slide("Progress exposes the scheduler assumptions", section: "03 / Liveness and fairness",
  source: "Dovetail/Temporal.lean · LeadsTo, Within · Properties/Trace.lean · WeakFairness, StrongFairness")[
  #cols([
    #card("Eventual response", [
      $ forall t, P(rho(t)) ==> exists u >= t, Q(rho(u)) $
      Every triggering state is eventually followed by a response.
    ])
  ], [
    #card("Bounded response", [
      $ forall t, P(rho(t)) ==> exists u in [t,t+k], Q(rho(u)) $
      The same obligation, with an explicit deadline $k$.
    ])
  ])
  #v(18pt)
  #text(size: 18pt)[*Weak fairness:* continuously enabled eventually $arrow.r$ taken infinitely often.\
  *Strong fairness:* enabled infinitely often $arrow.r$ taken infinitely often.]
  #v(14pt)
  #caution[Fairness can give eventual delivery while allowing arbitrarily long finite delays. A numerical deadline needs a stronger timing contract.]
]

#slide("Privacy compares observable distributions", section: "03 / Information flow",
  source: "Dovetail/Properties/Privacy.lean · PerfectPrivacy, DifferentialPrivacy")[
  #card("Perfect privacy", [
    $ x ~ y ==> L(x) = L(y) $
    Inputs with the same permitted public information have identical observed laws.
  ])
  #v(14pt)
  #card("Differential privacy", [
    $ L(x)(B) <= exp(epsilon) L(y)(B) + delta quad (epsilon >= 0, delta >= 0) $
    For every adjacent input pair $x,y$ and every observable event $B$.
  ])
  #v(14pt)
  #small[Specify the observer, adjacency and allowed disclosure. A result about released outputs does not cover an unmodeled timing, memory or logging side channel.]
]

#slide("Incentives depend on the deviation quantifier", section: "03 / Economic properties",
  source: "Dovetail/GameTheory.lean · EpsilonNash, Dominant, IndividuallyRational · Mechanisms/Combinatorial/VCG.lean")[
  #set text(size: 18pt)
  #card("Nash: one participant deviates from a fixed profile", [
    $ forall i,tau_i, U_i (sigma[i <- tau_i]) <= U_i (sigma) + epsilon $
    $epsilon >= 0$; exact Nash takes $epsilon = 0$.
  ])
  #v(12pt)
  #card("DSIC: truthful reporting against every other report profile", [
    $ u_i (theta_i,M(theta_i,b_(-i))) >= u_i (theta_i,M(b'_i,b_(-i))) $
    For all true types, other reports and unilateral alternative reports.
  ])
  #v(13pt)
  #small[Individual rationality: utility ≥ the specified outside option. Quasilinear examples use value minus payment. Fees, externalities and type averaging change the claim.]
]

#slide("Coalition resistance has several strengths", section: "03 / Joint deviations",
  source: "Dovetail/GameTheory.lean · StrongNash, ParetoCoalitionResistant, CoalitionModel")[
  #set text(size: 18pt)
  For a coalition $C$, let $U_i$ be baseline utility and $U'_i$ attacked utility.
  #v(10pt)
  #table(columns: (215pt, 1fr), inset: 13pt, stroke: 0.5pt + rgb("D4DFDD"),
    fill: (x,y) => if y == 0 { pale },
    [*Concept*], [*Rules out*],
    [No all-strict gain], [$forall i in C, U'_i > U_i$],
    [No Pareto gain], [$(forall i in C, U'_i >= U_i) and (exists i in C, U'_i > U_i)$],
    [No transferable gain], [$sum_(i in C) U'_i > sum_(i in C) U_i$])
  #v(15pt)
  #callout[Quantify over the intended joint attacks, including correlated private-memory policies where needed. Fixed-type expected utility differs from agreements made before types are drawn.]
]

#slide("A certificate proves a list of exact propositions", section: "03 / Evidence and assumptions",
  source: "Dovetail/Protocol/{Verification,Assurance,Assumptions}.lean · scripts/dovetail.py")[
  $ "Certificate"(B) equiv forall r in B."requirements", r."statement" $
  #v(12pt)
  #grid(columns: (1fr, 1fr, 1fr), gutter: 18pt,
    card("Logical audit", [Only `propext`, `Classical.choice`, `Quot.sound` in allowed proof dependencies.]),
    card("Model premises", [Named predicates and packages. Per-claim policies can allow or ban their use.]),
    card("Realization", [Actual network, storage, payments and utility must satisfy the chosen contracts.]))
  #v(17pt)
  #small[Allowing a premise does not prove it. A requirement can be any Lean proposition: semantic review must check that it expresses the intended claim about the model.]
]

#slide("Reliable broadcast: agree despite Byzantine relays", section: "04 / A distributed protocol",
  source: "Dovetail/Consensus/ReliableBroadcast/{Model,Safety,Liveness,Guarantees}.lean · 24 base requirements")[
  #cols([
    #card("Validated Bracha broadcast", [
      Fixed authenticated committee.\
      At most $f$ faults; $3f < n$.\
      ECHO an admissible source value.\
      READY after $n-f$ ECHOs or $f+1$ READYs.\
      Deliver after $2f+1$ READYs.
    ])
  ], [
    #card("Proved contract", [
      Cross-time agreement and finality\
      Integrity and external validity\
      Eventual delivery of a valid honest-source input\
      If one honest party delivers, all eventually do
    ])
  ])
  #v(16pt)
  #caution[Safety holds under arbitrary scheduling. The two progress results require honest-link and processing fairness. A faulty source may remain silent forever.]
]

#slide("Broadcast proofs extend through concrete execution", section: "04 / Beyond the quorum inequality",
  source: "ReliableBroadcast/{Programs,Composition,Contracts,CountableSchedules,Recovery,Guarantees}.lean · 9 integration requirements")[
  #grid(columns: (1fr, 1fr, 1fr), gutter: 18pt,
    card("Local programs", [Exact interpretation of participant handlers and their state transitions.]),
    card("Shared sessions", [Session routing, authenticated transport contracts, projection and fairness transfer.]),
    card("Recovery", [Durable crash/restart reasoning and fair scheduling for encodable payloads.]))
  #v(18pt)
  $ "honest transmissions" <= 2 n^2 + n $
  #small[Counts logical point-to-point transmissions from durable honest send slots, including loopback. Network retries and Byzantine traffic are outside this metric.]
  #v(14pt)
  #caution[This is reliable dissemination with static faults. Total-order consensus, adaptive corruption and membership changes within an instance need further models and proofs.]
]

#slide("Combinatorial allocation: truthful bundle bidding", section: "04 / A mechanism-design protocol",
  source: "Dovetail/Mechanisms/Combinatorial/{Allocation,VCG,Protocol}.lean · 23 requirements")[
  #card("Exact public-menu optimization + Clarke pivot payments", [
    $ a^* in arg max_(a in cal(A)) sum_i b_i (a) $
    $ p_i = max_(a in cal(A)) sum_(j != i) b_j (a) - sum_(j != i) b_j (a^*) $
  ])
  #v(16pt)
  #cols([
    #text(size: 18pt)[*Proved:* feasibility, full-menu welfare optimality, DSIC, individual rationality, no deficit and funded escrow settlement.]
  ], [
    #text(size: 18pt)[*Operational bridge:* bounded sealed reports and arbitrary private-memory unilateral attacks, against truthful outsiders.]
  ])
  #v(16pt)
  #small[Fixed identities and quasilinear utility without fees or externalities. IR assumes nonnegative values. Truthfulness covers rational tables; the full-menu solver is exponential.]
]

#slide("A truthful auction can still admit profitable collusion", section: "04 / A proved boundary",
  source: "Dovetail/Mechanisms/Combinatorial/Scenarios.lean · docs/COMBINATORIAL_AUCTION.md")[
  #set text(size: 18pt)
  Two resources, A and B. Job 0 values the pair at 10; job 1 values A at 6; job 2 values B at 6.
  #v(17pt)
  #table(columns: (1fr, 1fr, 1fr), inset: 14pt, stroke: 0.5pt + rgb("D4DFDD"),
    fill: (x,y) => if y == 0 { pale },
    [*Outcome*], [*Truthful reports*], [*Jobs 1 and 2 report 20 each*],
    [Allocation], [A → 1, B → 2], [A → 1, B → 2],
    [Payments], [4 each], [0 each],
    [True utilities], [2 each], [6 each])
  #v(18pt)
  #caution[The repo proves this coalition attack. It also proves that replacing exact maximization with a particular greedy rule breaks even unilateral truthfulness.]
]

#slide("Private selection: choose a useful answer privately", section: "04 / A privacy protocol",
  source: "Dovetail/Privacy/PrivateSelection/{Queries,Rational,ExactSampler}.lean · 11 requirements")[
  #cols([
    #card("Mechanism", [
      $N$ records, $k$ candidates.\
      $s_x (a)$ counts satisfied records.\
      Neighboring inputs replace one record.\
      Exact integer weights:
      $ w_x (a) = p^(s_x (a)) q^(N-s_x (a)) $
      $p >= q > 0$, $b = p/q$.
    ])
  ], [
    #card("Proved guarantees", [
      Sensitivity at most 1.\
      Normalize weights and sample exactly.\
      Pure DP: $epsilon = 2 ln b$.\
      For reference candidate $a_0$:
      $ Pr[s_x (A) <= s_x (a_0)-g] <= k exp(-g ln b) $
    ])
  ])
  #v(16pt)
  #small[This is empirical accuracy, not a generalization theorem. The ticket-based reference sampler is exact but can be exponentially large.]
]

#slide("The privacy theorem covers the adaptive DSL client", section: "04 / Composition and enforcement",
  source: "Dovetail/Protocol/PrivateService.lean · run_privacy, accepted_calls_bounded · PrivateSelection/Protocol.lean")[
  #card("Every terminating adaptive randomized client P", [
    $ x arrow.r "run"("service"(x,B),P) quad "is" quad (B epsilon,0)"-DP" $
    The law includes the public query/reply/refusal log, remaining budget and the client's return value.
  ])
  #v(18pt)
  #cols([
    #card("Enforced accounting", [The service consumes at most $B$ answer tokens and refuses after exhaustion. Clients cannot bypass the budget through the modeled API.])
  ], [
    #card("Fixed observer boundary", [Use the same client across neighboring inputs. The database is private; no extra database access is included.])
  ])
  #v(13pt)
  #small[Exposing the sampler's ticket total breaks every finite pure-DP bound in a checked witness. Resetting budgets across new service instances needs a separate composition policy.]
]

#slide("Shared infrastructure: fund overlapping needs", section: "04 / A coalition-resistant mechanism",
  source: "Dovetail/Mechanisms/CostSharing/{Core,Resources}.lean · 29 requirements")[
  #cols([
    #card("Public resources, private values", [
      Resource $r$ costs $c_r >= 0$.\
      Participant $i$ has fixed public needs.\
      Its private $v_i$ values its entire excludable bundle.
    ])
  ], [
    #card("Equal shares within each resource", [
      $ chi_i (S) = sum_(r " needed by " i) frac(c_r, abs({j in S : j " needs " r})) $
      For served $i in S$; unserved participants pay zero.
    ])
  ])
  #v(17pt)
  #callout[Start with everyone. Remove participants whose reported value is below their charge. Recompute and repeat until stable; at most $n$ elimination passes are needed.]
  #v(11pt)
  #small[The result is the greatest affordable set. Cross-monotonicity, exact cost recovery, individual rationality and the termination bound are proved.]
]

#slide("A concrete funding trace", section: "04 / Shared infrastructure example",
  source: "Dovetail/Mechanisms/CostSharing/Scenarios.lean · lake exe cost-sharing-demo")[
  #set text(size: 18pt)
  Resources A and B each cost 6. Four organizations have public needs and private values:
  #v(13pt)
  #table(columns: (1fr, 1fr, 1fr, 1fr, 1fr), inset: 11pt, stroke: 0.5pt + rgb("D4DFDD"),
    fill: (x,y) => if y == 0 { pale },
    [*Organization*], [*Needs*], [*Value*], [*Initial share*], [*Final charge*],
    [0], [A], [7], [2], [3],
    [1], [A + B], [6], [5], [6],
    [2], [B], [5], [3], [3],
    [3], [A], [1], [2 → removed], [0])
  #v(17pt)
  #callout[Serve {0, 1, 2}. Charges sum to 12, exactly covering both resources. True utilities are (4, 0, 2, 0). Recalculation is essential after removal.]
]

#slide("The main coalition theorem includes random attacks", section: "04 / What is proved",
  source: "CostSharing/Coalitions.lean · expected_group_strategyproof · CostSharing/Protocol.lean · arbitrary_memory_coalitions")[
  Fix the true values $v$ and any coalition $C$. Outsiders report truthfully.
  #v(14pt)
  #card("No Pareto improvement for the coalition", [
    $ (forall i in C, U_i (v) <= bb(E)[U'_i]) ==>
      (forall i in C, bb(E)[U'_i] = U_i (v)) $
    No joint attack can weakly help every member and strictly help one.
  ])
  #v(17pt)
  #cols([
    #text(size: 18pt)[*Symbolic result:* correlated lotteries over served sets, with integrable utilities. The proof reasons about all positive-probability outcomes.]
  ], [
    #text(size: 18pt)[*Actual execution:* arbitrary shared private memory and randomized coalition policies in the bounded sealed service, over two enabled rounds.]
  ])
  #v(16pt)
  #small[Values are fixed before averaging attack randomness. Utilities exclude side transfers, externalities and fees.]
]

#slide("Stronger resistance holds for truthful beneficiaries", section: "04 / Side transfers and boundaries",
  source: "CostSharing/Protocol.lean · served_coalition_resistance · Resources.lean · secession_resistance · Scenarios.lean")[
  #card("A coalition entirely inside the truthful served set", [
    If $C subset.eq S^*(v)$ and $sum_(i in C) t_i = 0$, then
    $ sum_(i in C) (bb(E)[U'_i] + t_i) <= sum_(i in C) U_i (v). $
    Balanced internal transfers cannot finance an aggregate gain.
  ])
  #v(14pt)
  #cols([
    #text(size: 18pt)[*Separate secession guarantee:* a served subgroup cannot increase aggregate utility by independently funding its required resources.]
  ], [
    #caution[*Checked boundaries:* bribing an unserved recruit can succeed; insurance before types are drawn can help; harmful withdrawal and welfare loss remain possible.]
  ])
  #v(12pt)
  #small[Coalition resistance concerns incentives. It does not imply Byzantine availability, false-name resistance or exact welfare maximization.]
]

#slide("Where to begin in the repository", section: "05 / Using Dovetail",
  source: "docs/README.md · GETTING_STARTED.md · DSL_REFERENCE.md · PROPERTY_REFERENCE.md · PROTOCOL_CATALOG.md")[
  #cols([
    #card("Learn the semantics", [
      1. Run the quota tutorial.\
      2. Read the formalization and DSL guides.\
      3. Choose a protocol near your problem.\
      4. Inspect its exact requirements and premises.
    ])
  ], [
    #code[```sh
lake env lean docs/examples/Quota.lean

python3 scripts/dovetail.py check \
  protocols/shared-infrastructure.json

lake exe cost-sharing-demo
```]
  ])
  #v(20pt)
  #callout[Ready for theoretical protocol design and Lean proof work. Further work is needed for efficient realized implementations, physical contracts, and adversary models beyond the proved scope.]
  #v(13pt)
  #small[Recorded baseline: 7,850 safe declarations audited; 7 typed-policy manifests and 14 legacy-policy manifests. The complete catalog includes successful properties and proved failure boundaries.]
]

#slide("Source map and further reading", section: "Appendix / Reproducibility",
  source: "Editable source: presentations/dovetail-introduction.typ · notes: presentations/NOTES.md · build: presentations/README.md")[
  #set text(size: 17pt)
  #table(columns: (1fr, 1.65fr), inset: 10pt, stroke: 0.5pt + rgb("D4DFDD"),
    fill: (x,y) => if y == 0 { pale },
    [*Topic*], [*Repository guide*],
    [Model and original intent], [`docs/FORMALIZATION.md` · `ORIGINAL_FORMALIZATION.md`],
    [Languages and mathematical properties], [`docs/DSL_REFERENCE.md` · `PROPERTY_REFERENCE.md`],
    [Broadcast and sealed auction], [`docs/RELIABLE_BROADCAST.md` · `AUCTION_PIPELINE.md`],
    [Allocation, privacy, coalition resistance], [`docs/COMBINATORIAL_AUCTION.md` #linebreak() `PRIVATE_SELECTION.md` · `SHARED_INFRASTRUCTURE.md`],
    [All modules and certified requirements], [`docs/MODULE_INDEX.md` · `PROTOCOL_CATALOG.md`],
    [Assumptions, limits and evidence], [`docs/ASSUMPTIONS.md` · `READINESS.md` #linebreak() `VALIDATION.md` · `protocol-output.json`])
  #v(16pt)
  #small[Each slide names its source definitions or theorems. The slides summarize the mathematics; the Lean propositions and proofs specify the exact domains and hypotheses.]
]
