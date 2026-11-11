// Reproduce with: python3 scripts/build_bitcoin_guide.py
// Mathematical exposition of the checked source baseline; no external assets.
#set document(title: "Bitcoin in Dovetail", author: "Dovetail project",
  date: datetime(year: 2026, month: 9, day: 23),
  description: "A mathematical guide to Bitcoin validation, assumptions, primitives, worked executions, and the limits of the proved consensus properties.")
#let ink = rgb("18313E")
#let teal = rgb("08777A")
#let muted = rgb("50616B")
#let rule = rgb("CBD9DC")
#let pale = rgb("EDF5F4")
#set page(paper: "a4", margin: (left: 45pt, right: 45pt, top: 47pt, bottom: 46pt),
  header: [#set text(size: 8pt, fill: muted)
    #grid(columns: (1fr, auto), [BITCOIN IN DOVETAIL], [MATHEMATICAL GUIDE])
    #v(5pt)#line(length: 100%, stroke: 0.5pt + rule)],
  footer: context [#set text(size: 8pt, fill: muted)
    #line(length: 100%, stroke: 0.5pt + rule)#v(5pt)
    #grid(columns: (1fr, auto), [Proof baseline · d5ff077 · 23 September 2026], [#counter(page).display("1")])])
#set text(font: "DejaVu Sans", size: 10.7pt, fill: ink, lang: "en")
#set par(justify: false, leading: 0.44em, spacing: 0.65em)
#set heading(numbering: none)
#show heading.where(level: 1): set text(size: 23pt, weight: "bold")
#show heading.where(level: 2): set text(size: 14pt, weight: "bold")
#show math.equation: set text(font: "New Computer Modern Math", size: 12pt)
#show math.equation: set block(above: 8pt, below: 8pt)
#show raw: set text(font: "DejaVu Sans Mono", size: 8pt)
#let small(body) = text(size: 8.4pt, fill: muted, body)
#let box(body) = block(width: 100%, inset: 11pt, radius: 3pt, fill: pale, body)
#let section(kicker, title, id) = {
  text(size: 9pt, weight: "bold", fill: teal, tracking: 0.65pt, upper(kicker))
  v(4pt)
  [#heading(level: 1, title)#label(id)]
  v(7pt)
}
#let guidepage(kicker, title, id, source, body) = {
  section(kicker, title, id)
  body
  v(1fr)
  small(source)
  pagebreak(weak: true)
}
#let pageof(id) = context counter(page).at(label(id)).first()
#let indexline(id, title) = block(above: 0pt, below: 5pt)[
  #grid(columns: (1fr, 18pt), column-gutter: 4pt,
    link(label(id), title), align(right, small(pageof(id))))
]
#let source-root = "https://github.com/idai-institute/dovetail/blob/d5ff077/"
#let src(path, body) = link(source-root + path, body)
#let btc(file, body) = src("Dovetail/Consensus/Bitcoin/" + file + ".lean", body)
#let excerpt(path, start, stop) = {
  let source = read("../" + path)
  assert(source.contains(start) and source.contains(stop), message: "Source excerpt markers changed")
  raw(start + source.split(start).at(1).split(stop).first(), block: true, lang: "lean")
}

#v(35pt)
#text(size: 10pt, weight: "bold", fill: teal, tracking: 0.8pt)[VALIDATION, EXECUTION, AND CONDITIONAL SECURITY]
#v(15pt)
#heading(level: 1, text(size: 36pt)[Bitcoin in Dovetail]) <cover>
#text(size: 20pt)[A mathematical guide]
#v(27pt)
#grid(columns: (1fr, 1fr, 1fr), gutter: 12pt,
  box([#text(size: 27pt, weight: "bold")[12]\\ Property families]),
  box([#text(size: 27pt, weight: "bold")[6]\\ Assumption topics]),
  box([#text(size: 27pt, weight: "bold")[6]\\ Primitive families]))
#v(24pt)
A node receives two incompatible payment histories. Both contain valid signatures. Both obey the issuance schedule. Which history does the node choose? Can the choice change later? Which answers follow from checking transactions, and which require a model of mining and communication?

This guide develops those questions from the executable Bitcoin model in Dovetail. It introduces the state and notation, defines the proved properties mathematically, and explains the proof ideas with worked examples. Assumption and primitive entries discuss what changes when a condition or operation is weakened. Four studies connect the pieces into executions and proofs.

*Scope.* The repository contains a substantial validation model and an isolated probabilistic mining experiment. Their proofs do not yet form an end-to-end Bitcoin network settlement theorem. The reference is Bitcoin Core v30.0; historical exceptions and all-input correspondence with Core remain incomplete.

*Reading level.* Familiarity with programming, sets, sums, and basic probability is enough. The main text uses mathematics. One study shows an actual DSL client and Lean proof, extracted directly from the checked sources.

*Evidence.* The Bitcoin certificate has 59 named requirements. The twelve property families below group those requirements and related library lemmas; they are not twelve new theorems. Worked numerical illustrations and proposed weaker variants are labeled separately from checked results.
#v(1fr)
#small[Source baseline: Dovetail commit d5ff077. Reference Core commit: d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3. This guide adds exposition, not new consensus proofs.]
#pagebreak()

#guidepage("Contents", "Find a definition, condition, or example", "contents", [The source map gives exact files and theorem names; all page numbers are clickable.])[
  #grid(columns: (1fr, 1fr), column-gutter: 25pt, [
    == Model and notation
    #indexline("state", "State: coins, transactions, and branches")
    #indexline("dsl", "The mathematical DSL")
    #indexline("pipeline", "Notation and the validation pipeline")
    == Properties
    #indexline("P01", "P01 · Conservation, fees, and burns")
    #indexline("P02", "P02 · The exact supply ceiling")
    #indexline("P03", "P03 · Spending a coin once")
    #indexline("P04", "P04 · Header and work arithmetic")
    #indexline("P05", "P05 · Maximum valid received work")
    #indexline("P06", "P06 · Every client and delivery schedule")
    #indexline("P07", "P07 · Bytes and structured objects")
    #indexline("P08", "P08 · Resource accounting")
    #indexline("P09", "P09 · Script execution semantics")
    #indexline("P10", "P10 · Signature arithmetic")
    #indexline("P11", "P11 · Finite mining-race risk")
    #indexline("P12", "P12 · The infinite hitting event")
    == Assumptions and alternatives
    #indexline("A01", "A01 · Evaluator conformance")
    #indexline("A02", "A02 · Initialization and rule identity")
    #indexline("A03", "A03 · Cryptography and ownership")
    #indexline("A04", "A04 · Delivery and progress")
    #indexline("A05", "A05 · The isolated race law")
    #indexline("A06", "A06 · Minority share and actual deficit")
  ], [
    == Primitives and alternatives
    #indexline("R01", "R01 · Parsing and serialization")
    #indexline("R02", "R02 · Consuming and creating coins")
    #indexline("R03", "R03 · Hashing, targets, and headers")
    #indexline("R04", "R04 · Script and signature checks")
    #indexline("R05", "R05 · Replay and branch selection")
    #indexline("R06", "R06 · Delivery and random sampling")
    == Worked protocol studies
    #indexline("study-money", "S01 · A block with a fee and a burn")
    #indexline("study-reorg", "S02 · Conflicting payments and a reorg")
    #indexline("study-proof", "S03 · A DSL client and its Lean proof")
    #indexline("study-risk", "S04 · What six confirmations tell us")
    == Review and reproduction
    #indexline("open", "What a network settlement proof needs")
    #indexline("evidence", "What the validation evidence means")
    #indexline("sources-properties", "Source map: property families")
    #indexline("sources-model", "Source map: models and references")
    #v(14pt)
    #box[
      *Evidence vocabulary*

      *Proved:* a named Lean theorem at the baseline.

      *Implemented:* an executable definition; only the cited aspects are proved.

      *Tested:* finite independently checked cases or compiled regressions.

      *Illustration / proposed:* explanatory arithmetic or a design change, without a new Lean certificate.
    ]
  ])
]

#guidepage("Model / 1", "Coins and branches are explicit state", "state", [Sources: UTXO.lean, Chain.lean, ForkChoice.lean.])[
  A Bitcoin-style ledger records *unspent transaction outputs*, abbreviated UTXOs. An output is identified by an *outpoint* $(d,j)$: a transaction identifier d and the output’s original index j. A coin stores its amount, locking script, creation height, and whether it came from a coinbase transaction.

  $ u = [(o_1,c_1), dots, (o_m,c_m)], quad
    B(u) = sum_(i=1)^m "value"(c_i). $

  Amounts are natural numbers of satoshis. One BTC is $10^8$ satoshis. The implementation represents u as a list and separately checks that its outpoint keys are unique. Treating it as a finite map is legitimate only under that uniqueness condition.

  == A transaction removes old coins and creates new ones
  An ordinary transaction names inputs, provides unlocking data, lists outputs, and carries version and lock fields. To accept it, the evaluator must find each input, enforce maturity and locks, run the applicable Script check, and verify the amount and uniqueness conditions. An output script is a spending policy; an address or a single owner is not a field of the formal coin.

  == A node remembers the branch it selected
  Write the chain state as $s=(H,u,W,a)$, where H is the header list, W cumulative work, and a the allowed post-genesis issuance. Headers are stored newest first; submitted block lists C run chronologically from immediately after genesis. A node is $n=(C,s)$. Write $n.u$ and $W(n)$ for the UTXO and work stored in its chain state.

  The initial state contains the fixed genesis header, its work, an empty UTXO, and allowance zero. The genesis reward is excluded from spendable state.

  #box[
    *Example.* If $u=[((d,0),7),((d,2),3)]$, suppressing coin metadata, then $B(u)=10$. Index 1 may be absent because that output was pruned as unspendable. Its absence does not renumber index 2. Spending $(d,0)$ leaves the three-satoshi coin available.
  ]

  Replaying an alternative branch reconstructs that branch’s UTXO from the initial state. It does not apply the alternative transactions to the old selected tip’s UTXO.
]

#guidepage("Model / 2", "The DSL describes interactions with a node", "dsl", [Sources: Dovetail/Protocol/Language.lean; ForkChoice.lean; Wire.lean.])[
  An interface consists of calls c and a reply type $R(c)$ for each call. The structured Bitcoin interface has
  $ "submit"(C) : "Admission", quad
    "tip" : "Header" times NN times "UTXO". $
  Admission is one of *invalid*, *retained*, or *adopted*. Retained means a valid candidate did not beat the incumbent’s work. The tip query exposes a header, work, and the UTXO in this model. This is a verification interface, not Bitcoin’s peer-to-peer wire API.

  == Programs have three constructors
  $ P ::= "pure"(x)
    quad | quad "call"(c, r mapsto P_r)
    quad | quad "sample"(mu, k mapsto P_k). $
  Pure returns x. Call asks the service and continues according to its reply. Sample draws from a finite probability distribution and continues according to the draw. Programs are terminating interaction trees; this does not impose one uniform call bound on all reply-dependent branches.

  A service S has an initial distribution and a handler
  $ S."invoke"(c,s) in "PMF"("State" times R(c)). $
  PMF means probability mass function. The Bitcoin handler is deterministic, represented by a point mass; a client can still randomize its requests.

  == State persists across calls
  Write $⟦ P ⟧_(S)(s)$ for the final state/result distribution. Then
  $ ⟦ "call"(c,k) ⟧_(S)(s)
    = S."invoke"(c,s) >>= ((s',r) mapsto ⟦ k(r) ⟧_(S)(s')). $
  The bind symbol $>>=$ means “sample the first law, then use its outcome to choose the next law.” It never resets the node between requests.

  #box[*Example.* Submit A, inspect the reply, possibly submit B, then query the tip. The safety theorem quantifies over this client and every other well-typed client, including a client that deliberately submits malformed branches.]

  The byte interface replaces each structured block in C with its serialized bytes. Parsing is part of that handler; the client cannot bypass it by choosing the byte interface.
]

#guidepage("Model / 3", "Notation and the validation pipeline", "pipeline", [Sources: Chain.lean, ForkChoice.lean, Wire.lean, Concrete.lean, Network.lean.])[
  #table(columns: (75pt, 1fr), inset: 7pt, stroke: 0.4pt + rule,
    [Symbol], [Meaning in this guide],
    [$u, B(u)$], [UTXO state and its sum of retained amounts],
    [$s, n, C$], [Chain state, node, and chronological candidate branch],
    [$pi$], [The six functions in the `Primitives` record],
    [$tau$], [Fixed admission clock supplied to validation],
    [$V_(pi,tau)(C)$], [Replay result: a chain state or failure $bot$],
    [$"supp"(mu)$], [Outcomes of positive mass in a discrete law $mu$],
    [$q, z, t$], [Attacker winning probability, actual deficit, discoveries],
    [$prec.eq$], [Prefix relation between chronological chains])

  == A submitted candidate passes through several checks
  #box[
    Bytes → decoded blocks → contextual header/body checks → sequential UTXO and Script execution → replay result → compare work → selected node state.
  ]
  Decoding alone establishes neither valid signatures nor acceptable issuance. Header proof of work alone does not validate the transactions. A candidate is selected only if replay succeeds and its work strictly exceeds the incumbent’s.

  == Two separate executions exist
  The node/network development runs this pipeline under arbitrary candidate delivery. Its monetary guarantees are deterministic support properties: every possible supported execution stays within the cap.

  The mining development samples winners of an isolated race and studies the probability of ever erasing a deficit. Its state is a natural-number gap, not a node, UTXO, or private block tree. No theorem currently maps the full network execution to that race.

  *How to read an implication.* “If replay succeeds, the balance is bounded” does not say a valid branch must arrive or be accepted eventually. “If an implementation follows the evaluator, it inherits the bound” leaves evaluator conformance as a deployment obligation.
]

#guidepage("Properties / P01", "Conservation accounts for both fees and burns", "P01", [Proved: UTXO.lean: transaction_conservation, createOutputs_balance; Chain.lean: execution_conservation.])[
  For an accepted ordinary transaction T, let f be its fee, d the sum of its syntactically pruned outputs, and u′ the resulting UTXO. Then
  $ B(u') + f + d = B(u). $
  The theorem also proves uniqueness of the resulting outpoint keys. It quantifies over every transaction identifier function and Script checker: successful execution cannot manufacture extra value even if the checker is permissive.

  == Why the equation has three terms
  Input amounts are removed from u. Output amounts are no larger than those inputs. The difference is the fee. Retained outputs enter u′; outputs beginning with OP_RETURN or having scripts longer than 10,000 bytes are pruned and contribute to d.

  The fee is the difference between input value and *all* output value. A burned output therefore cannot be collected again as a fee.

  #box[
    *Illustration.* Start with 20 satoshis, spend inputs totaling 10, and create a retained output of 7 and an OP_RETURN output of 2. The fee is 1. Ten untouched satoshis remain, so $B(u')=17$ and $17+1+2=20$.
  ]

  == Proof idea
  Removing one input reduces the balance by exactly that coin’s value. Induction sums this over inputs. A second lemma partitions new outputs into retained and pruned value. The successful amount guard makes natural-number subtraction exact, giving the equation.

  Sequential execution sums the same identity over transactions:
  $ B(u_"final") + sum_i f_i + sum_i d_i = B(u_"initial"). $
  Each transaction sees the UTXO left by its predecessor, including outputs created earlier in the same block.

  *Boundary.* Conservation is a statement about quantities. A thief spending a victim’s coin without creating extra satoshis would still satisfy this equation. Authorization requires a different proposition.
]

#guidepage("Properties / P02", "The issuance allowance is tied to height", "P02", [Proved: Arithmetic.lean: scheduledSupply_exact; Supply.lean: subsidyPrefix_bounded; Chain.lean: replay_supply_cap.])[
  Let h be block height, with genesis at height zero. The halving epoch and subsidy are
  $ e(h)=floor(h/"210,000"), quad
    S(h)=floor("5,000,000,000" / 2^(e(h))), $
  with the implementation’s explicit zero branch from halving index 64. Integer rounding already makes the subsidy zero from index 33, or height 6,930,000.

  The finite sum of all scheduled subsidies, including genesis, is
  $ Q = "210,000" sum_(e=0)^32 floor("5,000,000,000" / 2^e)
      = "2,099,999,997,690,000". $
  This is 20,999,999.9769 BTC, an issuance ceiling rather than actual circulating or economically spendable supply.

  == Two invariants combine into the bound
  At every accepted replay state with next height $h=|H|$,
  $ B(u) <= a, quad a + S(0) = sum_(j=0)^(h-1) S(j). $
  The allowance a is not an unconstrained field used to make the inequality easy. A separate induction proves it equals the post-genesis schedule accumulated at that height. Hence
  $ V_(pi,tau)(C)=s => B(s.u)+"5,000,000,000" <= Q. $

  #box[*Illustration.* The last nonzero epoch pays one satoshi per block. Genesis contributes to Q but never to the modeled UTXO. Underclaiming a reward or burning outputs can make the balance smaller than the bound. Lost keys do not remove outputs from the sum.]

  == Proof idea
  Transaction conservation limits each block’s net increase to its coinbase outputs minus fees and burns. The coinbase guard caps outputs by subsidy plus fees. This preserves $B(u)<=a$. A second induction tracks the schedule, and an epoch-sum proof bounds every finite prefix by Q.

  The theorem holds for every accepted branch and every reorganization depth. It needs no mining majority or delivery-fairness premise.
]

#guidepage("Properties / P03", "A consumed outpoint is unavailable in that state", "P03", [Proved: takeCoin_absent, takeCoin_missing. Checked examples: Scenarios.valid_reorganization; demos/BitcoinDemo.lean.])[
  Let $"Unique"(u)$ say that u has no duplicate outpoint keys. If removing outpoint o succeeds,
  $ "takeCoin"(o,u)=(c,u'), quad "Unique"(u)
    => o in.not "keys"(u'). $
  A missing outpoint cannot be removed. Thus listing the same input twice cannot spend that coin twice: the second lookup sees the state after the first removal.

  == The statement is local to a ledger state
  Suppose one branch spends o to Alice and another spends o to Bob. Each can be valid when replayed independently from their common ancestor. The two branches represent alternative states; they do not add together into one ledger.

  #table(columns: (1fr, 1fr), inset: 9pt, stroke: 0.4pt + rule,
    [Execution], [Outcome],
    [Consume o, then immediately consume o again], [The second lookup fails.],
    [Replay A spending o to Alice], [May be valid.],
    [Replay B spending o to Bob from the ancestor], [May also be valid.],
    [Adopt B after A because B has more work], [Alice’s branch-dependent output disappears.])

  == Identity and time matter
  A created output has the transaction identifier and its original output index. The fresh-ID guard checks against the current UTXO; it is not a permanent archive of all transaction identifiers ever used. Do not strengthen the local removal lemma into a global theorem that an identifier can never reappear under arbitrary identifier functions.

  *Maturity example.* A coinbase created at height 1 cannot be spent at height 100; the first permitted height is 101 because $1+100<=101$. Maturity constrains spend eligibility. It does not make the block containing that coinbase irreversible.

  *Boundary.* The model proves local input removal and exhibits reorganizations. A payment-settlement theorem must additionally bound the probability that a relevant conflicting branch becomes selected later.
]

#guidepage("Properties / P04", "Accepted headers obey the implemented checks", "P04", [Proved: checked_pow; blockWork_positive; blockWork_antitone; clamp_bounds; connect_header.])[
  Decode a header’s compact target into T and sign/overflow indicators. The proof-of-work check requires a positive, bounded target with no sign or overflow error and
  $ "hash"(b) <= T, quad 0 < T <= 2^224-1. $
  For such a target the modeled work contribution is
  $ w(T)=floor(2^256/(T+1)). $
  Work is positive when $T<2^256$. If $T_1<=T_2$, then $w(T_2)<=w(T_1)$: a harder target receives no less work.

  == Work is different from block count
  #box[
    *Checked arithmetic example.* Let $T_1=2^224-1$ and $T_2=2^223-1$. Then $w(T_1)=2^32$ and $w(T_2)=2^33$, so three blocks at T₁ have less work than two at T₂. This compares target lists; it does not claim both lists are valid mainnet branches with the required retarget history.
  ]

  Contextual validation also checks the parent digest, expected difficulty, median timestamp, future-time admission bound, height range, and version rules. Successful `connect` entails `headerValid = true` by exposing the actual acceptance guard.

  == Retargeting has a precisely bounded input
  With target interval $D="1,209,600"$ seconds, the elapsed time is clamped to $[D/4,4D]$. The pre-encoding new target is
  $ min(T_"limit", floor(T_"old" dot "clamp"(Delta)/D)). $
  Compact encoding rounds this integer representation. Between 2016-block boundaries, the expected bits remain unchanged.

  *Boundary.* These are proofs about executable Lean rules. They do not prove all-input equivalence to Core’s arithmetic, nor that finding accepted hashes requires a stated amount of computation. Natural-number accumulated work also differs from a bounded machine representation.
]

#guidepage("Properties / P05", "A node selects maximum valid received work", "P05", [Proved: submit_work_monotone; maximum_valid_work; delivery_order_work_agreement; invalid_cannot_replace.])[
  Submission first replays the candidate and then compares work:
  $ "submit"(C,n)=cases(
    (n,"invalid") & "if" V(C)=bot,
    ((C,s),"adopted") & "if" V(C)=s " and " W(s)>W(n),
    (n,"retained") & "otherwise".
  ) $
  Here V uses the same fixed primitive functions and admission clock throughout.

  == Three guarantees follow from this rule
  Selected work never decreases. Invalid candidates cannot replace the incumbent. After processing a finite list L of candidates, each valid member’s work is at most the final selected work:
  $ C in L and V(C)=s => W(s)<=W("receiveAll"(L,n)). $
  Starting from the same incumbent, any permutation of L produces the same final work value.

  #box[
    *Illustration.* Start at work 100 and receive valid candidates of work 120, 110, 120, and 140, plus an invalid candidate claiming 1,000. The final work is 140 in every order. If the 140 candidate is absent, the two distinct 120-work branches can lead to different selected tips depending on which arrives first.
  ]

  == Proof idea
  A single accepted update strictly raises work; every other case preserves it. The selected work dominates each processed candidate. Induction preserves domination as later messages arrive. A separate upper-bound induction shows that work cannot exceed the maximum of the initial incumbent and the valid candidates. These bounds give order independence of the value.

  *Boundary.* Equal work does not imply equal chain. Receiving the same candidate multiset is a premise of the order theorem, not a property of the network. This result alone proves neither eventual agreement nor common prefix between honest nodes at different times.
]

#guidepage("Properties / P06", "Safety covers adaptive clients and arbitrary delivery", "P06", [Proved: every_program_validated; Concrete.every_program_supply; Network.all_nodes_supply_cap.])[
  A node is validated when replay of its stored chain returns its stored state:
  $ I_(pi,tau)(n) := V_(pi,tau)(n.C)=n.s. $
  Every program P preserves this predicate from a validated start:
  $ I(n) => forall (n',x) in "supp"(⟦ P ⟧(n)), I(n'). $
  The quantifier includes reply-dependent requests and finite-support random sampling. The client need not follow a recommended honest script.

  == Lift from one node to a population
  A network state assigns a node to every index in a finite population. Each environment action either does nothing or submits an arbitrary whole branch to one node. For every environment strategy η, participant profile σ, finite horizon t, and supported history h,
  $ forall i, B(h."current"(i).u)+S(0)<=Q. $
  Dropping, repeating, fabricating, and reordering submissions cannot violate this invariant through the modeled interface.

  #box[
    *Example.* Deliver A only to node 0 and B only to node 1. Both tips can remain valid and disagree. The supply inequality holds separately at each node. Adding their balances would count alternative copies of the ledger and is not the theorem’s meaning.
  ]

  == Proof idea
  Submit either retains the validated node or installs a state returned by replay. Tip leaves state unchanged. Induction over the three program constructors propagates this fact through any client. For the arena, a delivery changes at most one node; the general invariant theorem lifts step preservation to all finite executions.

  *Boundary.* Arbitrary delivery is a broad adversary for this safety property. The arena has no hash-query costs, mining strategy, mempool, or latency clock. Its participants have trivial actions; the environment chooses deliveries. It is not already a model of strategic miners.
]

#guidepage("Properties / P07", "Parsing and serialization have both directions", "P07", [Proved: Wire.decodeBlock_bytes; WireRoundtrip.block_append, decodeBlock_roundtrip, block_encoding_injective, submit_encoded; transaction analogues.])[
  Let E encode a structured object and D decode a complete byte string. Successful exact decoding proves
  $ D(b)="some"(x) => E(x)=b. $
  This follows from an actual re-encoding equality guard. By itself it would allow a parser that rejects everything.

  == Completeness is proved separately
  Representability requires nonempty transaction inputs, bounded vector/script/witness lengths, and output amounts in range. A representable block also bounds its transaction count. These predicates do not mention parser success.

  For representable x, the prefix parser consumes its encoding and preserves every suffix r:
  $ "parse"(E(x) ++ r)="some"(x,r). $
  For encodings no longer than 4,000,000 bytes, exact decoding therefore satisfies $D(E(x))="some"(x)$. The encoder is also injective on the representable domain, without any hash-injectivity premise.

  #box[
    *Illustration.* A prefix parser can read a transaction followed by another transaction and return the remaining bytes. An exact transaction decoder rejects those extra bytes. Completeness of one does not imply that the other should accept a suffix.
  ]

  == The byte service refines structured submission
  For a branch of representable blocks satisfying each byte-length bound,
  $ "submitBytes"([E(b_1),dots,E(b_m)],n)
    = "submitStructured"([b_1,dots,b_m],n). $
  Both the final node and the admission reply agree. This closes a concrete gap between authored block objects and their serialized inputs.

  *Boundary.* Representable is not consensus-valid. Parsing a transaction does not prove its inputs exist or its scripts succeed. These theorems relate Lean encoders and parsers, not every Core C++ deserialization behavior. Encoding injectivity also says nothing about collisions after hashing the encoding.
]

#guidepage("Properties / P08", "Resource checks count the executed context", "P08", [Proved: Sigops.count_specification; execution_sigops; connect_sigop_limit; Script.Evaluation.stack_bound.])[
  The body guard caps modeled block weight at 4,000,000 and contextual signature-operation cost at 80,000. With the concrete realization, weight is computed from the base and witness-inclusive encodings:
  $ "weight"(b)=3 |E_("base")(b)|+|E_("total")(b)|. $
  Weight is a protocol accounting unit, not a theorem about execution time or RAM.

  == Signature-operation counting sees actual scripts
  Legacy, P2SH, and witness-v0 counting use the appropriate instruction rules and spent outputs. Opcode-looking bytes inside pushed data are data; they are not counted as instructions. Malformed pushes preserve already accumulated cost according to the implemented scanner.

  The executable scanner is equivalent to a fuel-free scanning relation. Another theorem relates transaction counting to the UTXO at each transaction’s actual turn. An accepted block has contextual cost at most 80,000.

  #box[
    *Example.* T₁ creates an output with a P2SH script. T₂ spends it later in the same block. T₂’s counting context must include that new output. Counting against only the parent block’s UTXO would lose the redeem-script context. The execution/counting theorem follows the evolving state.
  ]

  == Tapscript uses a separate budget
  A successful nonempty signature check with a recognized 32-byte key costs exactly 50 budget units in the proved predicate. The interpreter separately enforces this budget. It is not simply another term in legacy sigop counting.

  Successful instruction evaluation preserves the combined main/alternate stack limit of 1,000 when it holds initially. Upgrade success paths can bypass ordinary instruction execution; this stack theorem must not be generalized to every accepted witness.

  *Boundary.* With arbitrary `Primitives`, the generic weight guard constrains the supplied weight function. The concrete realization supplies the actual encoding-based computation. Neither form is a machine-resource or denial-of-service performance proof.
]

#guidepage("Properties / P09", "Script execution has an independent step relation", "P09", [Proved: Script.runFuel_iff; Evaluation.stack_bound; verify_unspendable; tapscript_signature_checked.])[
  The evaluator carries stacks, conditionals, instruction context, and budgets. Its recursive implementation uses fuel. A separate relation $E(c,"script","bytes",s,s')$ describes successful decoding and execution of actual instructions without a fuel parameter.

  The central correspondence is
  $ |"bytes"|<=f =>
    ("runFuel"(c,"script",f,"bytes",s)="some"(s') <=> E(c,"script","bytes",s,s')). $
  Each decoded instruction consumes bytes. This progress supplies enough fuel; the relation is not defined by simply asserting the evaluator succeeded.

  == Pruning has a semantic justification
  An output whose locking script begins with OP_RETURN, or exceeds 10,000 bytes, cannot verify under the implemented checker, for any unlocking data. That theorem supports the accounting decision to omit those outputs from the UTXO.

  #box[
    *Example.* An OP_RETURN output carrying two satoshis still counts among the transaction’s outputs when computing its fee. It does not become a spendable UTXO entry. The unspendability theorem and the burn equation address different parts of this behavior.
  ]

  == A successful signature instruction has a precise consequence
  For tapscript, if the signature is nonempty and the public key has exactly 32 bytes, a successful `checkSig` result entails a successful concrete Schnorr check and a 50-unit budget deduction. Empty signatures and future key types have different rules and are excluded from this statement.

  *Boundary.* A relation between two descriptions of Lean execution is not yet a proof of equivalence to all Core executions. A successful concrete signature predicate also does not prove an adversary could not produce that signature. Arithmetic correspondence and cryptographic unforgeability are separate claims.
]

#guidepage("Properties / P10", "Prime moduli and modular exponentiation are proved", "P10", [Proved: SecpArithmetic.lean: powMod_eq; SecpPrimes.lean: p_prime, n_prime; ModularCertificate.lean: bounded-power correctness.])[
  The executable signature code uses the secp256k1 field modulus p and scalar modulus n. The repository proves `Nat.Prime p` and `Nat.Prime n` for the actual constants used by that code.

  For every natural-number base a, modulus m, and exponent e, binary modular exponentiation satisfies
  $ "powMod"(a,m,e)=a^e mod m. $
  This arithmetic equality does not require m to be prime. For $m>0$, the result is also less than m.

  == Certificates reduce large claims to bounded arithmetic
  The primality proofs reconstruct Lucas/Pratt certificates in Lean’s kernel. A bounded modular-power evaluator proves
  $ e<2^f => "powerFuel"(f,m,"acc",a,e)=("acc" dot a^e) mod m. $
  This avoids constructing enormous unreduced powers. Certificate data is attributed in the source and third-party notice. No primality axiom or native-decision proof is introduced.

  #box[*Illustration.* Repeated squaring computes $3^5 mod 7=5$. A proof that the executable computation equals this mathematical remainder is a correspondence theorem. A proof that 7 is prime is a different theorem. Neither proves a curve’s generator has a particular order.]

  == What remains between arithmetic and authorization
  The intended elliptic-curve group, its cardinality, generator order, and executable point-operation correspondence still need proofs. The verifiers and signature-message encodings need all-input specification correspondence. Unforgeability then requires a security experiment and assumptions or reductions about feasible adversaries.

  *Boundary.* “The field modulus is prime” must not be paraphrased as “Bitcoin signatures are proved secure.” The implemented ECDSA and Schnorr checks have useful finite independent test evidence, but the completed mathematical claims are the narrower ones stated here.
]

#guidepage("Properties / P11", "A minority attacker has a bounded finite catch-up chance", "P11", [Proved: MiningRace.recurrence, harmonic, catchup_bound, all_attacker_lower_bound.])[
  The isolated race starts with an actual deficit $Z_0=z$. Each discovery independently belongs to the attacker with probability q, where $0<=q<=1$. Zero is absorbing. For positive deficit,
  $ Z_(t+1)=cases(Z_t-1 & "with probability "q,
    Z_t+1 & "with probability "1-q). $
  Reaching zero counts as attacker success, even though it is only a tie. Time t counts discoveries, not seconds or observed confirmations.

  Define $p_(t)(z)=Pr[Z_t=0 | Z_0=z]$. Absorption makes this the probability of having caught up by t. The PMF semantics gives the recurrence
  $ p_(t+1)(z+1)=q p_(t)(z)+(1-q)p_(t)(z+2). $

  == The exponential bound is derived
  For $q<1/2$, put $r=q/(1-q)$. Then for every finite t and z,
  $ p_(t)(z)<=r^z. $
  The function $f(z)=r^z$ satisfies $f(0)=1$ and the harmonic identity
  $ q f(z)+(1-q)f(z+2)=f(z+1). $
  Induction on t, the recurrence, and nonnegative weights prove the inequality. The probability bound is not an assumption field.

  #box[*Illustration.* With $q=1/4$ and actual deficit 3, the bound is $(1/3)^3=1/27$, about 3.70%. Three consecutive attacker discoveries already have probability $q^3=1/64$, about 1.56%, and reach zero.]

  The lower bound $q^z<=p_(z)(z)$ witnesses positive finite-margin risk for every $q>0$. At $z=0$ success is immediate; at $q=0,z>0$ it is impossible in this model.

  *Boundary.* The theorem assumes this specific IID, fixed-difficulty race. It does not optimize over withholding strategies, include delayed honest branches, or infer the deficit from a merchant’s observations.
]

#guidepage("Properties / P12", "The bound covers the actual infinite hitting event", "P12", [Proved in InfiniteRace.lean: infiniteRace_marginal, infiniteRace_hitWithin, ever_catchup_bound, ever_catchup_lower_bound.])[
  An infinite path is a function $omega:NN->NN$. The repository constructs the path measure $mu$ from the initial point mass at z and the race’s transition kernel. Define
  $ H_t={omega : exists i<=t, omega(i)=0}, quad
    H={omega : exists i, omega(i)=0}. $
  These are events in the path space, not a new probability variable assumed to satisfy a desired inequality.

  == Finite and infinite executions agree
  The infinite process’s endpoint at time t has the same law as the finite PMF. More strongly, absorption on supported prefixes proves
  $ mu(H_t)=p_(t)(z). $
  Since $H_0 subset.eq H_1 subset.eq dots$ and $H=union.big_(t in NN) H_t$, continuity from below gives
  $ q^z <= mu(H) <= (q/(1-q))^z quad "when " q<1/2. $
  The lower bound uses the event consisting of the first z discoveries all belonging to the attacker. The certificate establishes an upper bound, not equality with the exponential expression.

  #box[*Illustration.* For $q=1/4,z=3$, every finite-horizon bound is 1/27, and the same upper bound applies to ever hitting zero over an unbounded number of discoveries. There is no arbitrary simulation cutoff in this theorem.]

  == Endpoint marginals alone are insufficient for transfer
  Two processes can have identical marginal distributions at each time but different dependence between times. Reusing one fair bit forever and independently drawing a fair bit each round both have fair endpoint bits; their “ever see 1” probabilities differ.

  The internal infinite theorem proves the needed joint-path construction and absorption. The current external race assumption package only equates finite endpoint laws, so it exports the finite bound. It cannot automatically transfer the infinite event theorem to an arbitrary external process.

  *Boundary.* This closes the finite-to-infinite step within the isolated race. It does not close the separate network-to-race refinement gap.
]

#guidepage("Assumptions / A01", "A deployment must follow the evaluator", "A01", [Implemented package: node-evaluator-realization, in Dovetail/Examples/BitcoinAssumptions.lean. Weaker contract below is illustrative.])[
  The model’s certificate has no external-premise dependencies. Applying a model theorem to a separate implementation requires a connection between their behavior. The node package states equality of final-node laws for every adaptive structured client P and fixed clock τ:
  $ L_("actual")(tau,P)
    = "map"("fst", "run"(S_(pi,tau),P)). $
  Fst projects the node from the evaluator’s node/result pair. This contract includes rejection, replay, and branch selection. It does not say the evaluator implements every historical Bitcoin rule.

  == A premise is not a new logical axiom
  The contract is a typed predicate on a subject containing raw execution laws. A conditional argument proves supply safety from that predicate. The policy checker can allow or ban the package independently of the race package. A reference subject satisfies both packages by using the actual modeled laws, establishing joint satisfiability.

  The reference node subject uses the explicitly synthetic scenario primitives. It witnesses the contracts’ consistency; it is not evidence that a deployed Bitcoin node conforms to them. Concrete byte-service safety is a separate unconditional model theorem.

  #box[
    *Example.* An implementation that silently credits an extra output after every submission violates the contract. Its behavior does not become covered because the rest of its parser and fork choice resemble the reference.
  ]

  == Weaker alternative: correct steps or harmless refusal
  Exact law equality is stronger than an invariant needs. One could allow an implementation to choose either the reference handler result or unchanged state with a refusal reply. Each branch preserves validation if the input node was validated. Induction would preserve monetary safety.

  This is a proposed alternative contract, not a checked Bitcoin package. It permits a server to refuse forever, so it loses behavioral equality and any progress guarantee. It makes the tradeoff visible without assuming the desired final supply inequality as a premise.
]

#guidepage("Assumptions / A02", "Initialization and rule identity are model choices", "A02", [Sources: Chain.initialState, Monetary, Scheduled; ForkChoice.every_program_validated; docs/bitcoin/BITCOIN_OPEN_OBLIGATIONS.md.])[
  The initial node is anchored at the specified genesis header and has no spendable coins. Supply safety combines amount preservation with the schedule derived from this start. An arbitrary imported UTXO snapshot is not automatically a state covered by replay.

  == Some conditions live in definitions
  These choices are not entries in the two deployment assumption packages:
  - Mainnet-shaped subsidy, retarget, activation, and lock rules.
  - A fixed admission clock τ; future-time acceptance uses $tau+7200$.
  - Fresh transaction identifiers relative to live UTXOs, without BIP30 historical overwrite exceptions.
  - Unbounded natural-number cumulative work and an incumbent-wins tie rule.

  Changing these definitions changes the protocol under discussion. An empty external-premise list does not mean the model has no scope restrictions.

  #box[
    *Example.* A supplied snapshot claims allowance 100 and balance 90. That satisfies $B(u)<=a$, but says nothing about whether the chain height justifies allowance 100. The separate schedule invariant and a replay witness prevent this gap.
  ]

  == Weaker alternative: begin at any validated node
  The existing `every_program_validated` theorem already accepts any initial node n with $V_(pi,tau)(n.C)=n.s$. Thus the preservation part need not begin at genesis on each client session. A validated checkpoint can be used as the starting state of that theorem.

  Establishing the replay witness is still necessary. A proof for an arbitrary monetary state would preserve only the stated monetary invariant; it would not authenticate the snapshot’s history, entitlements, or schedule. Optimizing checkpoint verification is a further refinement problem.

  *Historical boundary.* The model contains selected activation rules and two Script-flag exception hashes. It does not claim complete historical-mainnet replay or all-input Core equivalence. That limitation applies even when every Lean proof checks.
]

#guidepage("Assumptions / A03", "Ownership needs a policy and a security experiment", "A03", [Sources: Primitives; Concrete; ScriptVerify; Secp256k1; docs/bitcoin/BITCOIN_OPEN_OBLIGATIONS.md. No authorization package is currently certified.])[
  There is no theorem here saying “every accepted spend was approved by its rightful owner.” Such a statement first needs a spending policy, a definition of approval, an adversary’s capabilities, and an observation boundary.

  A possible target for a single-key policy is
  $ forall A in cal(A),
    Pr["fresh accepted spend without authorization by the key holder"]<=epsilon. $
  The class $cal(A)$ must specify resources, signing queries, key compromise, and what counts as a fresh message. Signature-message rules matter: some modes deliberately commit to only parts of a transaction.

  == Three distinct obligations
  *Execution:* the checker actually runs the intended signature predicate on the intended message. Parts of this connection are implemented and locally proved.

  *Correspondence:* executable hashes, curve arithmetic, and verifiers agree with their mathematical specifications for all relevant inputs. This is incomplete.

  *Security:* a bounded adversary cannot forge a qualifying signature except with bounded probability under explicit cryptographic assumptions. This experiment and reduction are not established in this Bitcoin development.

  #box[
    *Example.* Replacing the Script checker by “always true” allows unauthorized spending, but the generic conservation and supply theorems still hold. They were quantified over this callback too. This exposes their exact strength rather than a hidden ownership premise.
  ]

  == Weaker alternative: preserve value without restricting the spender
  An intentionally anyone-can-spend output can be useful for a toy accounting model. It needs no exclusive-owner claim. Choosing such a policy, or the permissive scenario backend, keeps the generic monetary theorem but gives up the intended spending restriction.

  Cryptographic hardness is likewise unnecessary for the abstract amount proof. It becomes relevant to linkage identity, transaction identity, mining difficulty, and authorization claims when those are stated against computational attackers.
]

#guidepage("Assumptions / A04", "Safety tolerates silence; progress cannot", "A04", [Sources: Network.arena, all_nodes_supply_cap; Scenarios.partition_disagreement. Suggested progress assumptions are not Bitcoin theorems.])[
  The network environment may withhold every branch forever. Each node then stays at genesis, obeying the supply cap. This behavior demonstrates why a theorem under arbitrary delivery can be strong for safety and say nothing about useful progress.

  == Agreement and growth need a delivery model
  To study progress, specify when an honest broadcast becomes available to other honest nodes and when they process it. Eventual delivery, bounded delay, and bounded delay only after some stabilization time are different premises. Mining resource and timing assumptions must be stated alongside them.

  #box[
    *Checked boundary.* Two nodes receive distinct one-block branches and no further messages. Both branches are validated and the tips disagree. No theorem can rule this out while keeping all such schedules allowed.
  ]

  == Weaker alternative: retain only the safety requirement
  Removing fairness already fits the implemented arena and its supply theorem. No new proof is needed to cover suppressed messages. But claims such as “every valid payment eventually appears” cannot follow: a scheduler may never deliver the payment’s branch.

  For an illustrative finite delivery contract, require two nodes with the same incumbent to receive the same candidate multiset. The existing theorem gives equality of final work values. It still permits distinct tips at a maximum-work tie.

  == Fairness alone is not a settlement argument
  Even if every broadcast eventually arrives, arrivals may be arbitrarily late. Private blocks need not be broadcast when they are found. A meaningful probabilistic settlement theorem must model honest mining, adversarial withholding, and delivery jointly; it cannot replace those dynamics with “the network eventually agrees.”

  The current arena observes complete node states and submits whole branches. It is an abstraction for checking validation safety, not a faithful model of peer bandwidth, topology, packet queues, or eclipsing attacks.
]

#guidepage("Assumptions / A05", "The mining package identifies a particular law", "A05", [Implemented package: isolated-minority-mining-model; premise mining/isolated-iid-fixed-difficulty-race.])[
  The race package assumes that an externally supplied endpoint law agrees with the modeled race for every q, horizon t, and starting deficit z:
  $ L_("race")(q,t,z)="run"_("walk")(q,t,z). $
  Its interpretation is independent block winners, fixed difficulty, one common honest branch, a specified actual starting gap, and success at a tie. The conclusion is the finite-horizon catch-up bound when $q<1/2$.

  == An execution law is a substantive premise
  The contract specifies the entire endpoint distribution, not merely the desired upper bound. That avoids assuming the conclusion. It still needs justification for any process claimed to represent it. No proof currently derives it from concrete hash queries or the node/network model.

  #box[
    *Example.* A process alternates honest and attacker wins deterministically. Even if its long-run attacker fraction is one quarter after a suitable periodic pattern, its discovery law is not IID Bernoulli. A long-run average alone cannot justify this package.
  ]

  == Weaker alternative: bound conditional attacker probability
  Consider an illustrative walk with the same absorbing ±1 updates, but history-dependent win probabilities $q_t<=q_*<1/2$. Let $r=q_* /(1-q_*)$ and $f(z)=r^z$. Because $f(z-1)>=f(z+1)$, lowering the next-step attacker probability cannot increase its conditional expected potential above f(z).

  This suggests a supermartingale proof of the same style of hitting bound. It is a mathematical design direction, not an additional Lean Bitcoin theorem or selectable assumption package. A real network still needs a refinement to those ±1 updates; varying difficulty or divergent honest work is not handled merely by allowing dependence.

  For an external infinite-event claim, a full path-law or transition refinement is also needed. The implemented package’s endpoint equalities by themselves do not prove absorption or the joint law of a separate path process.
]

#guidepage("Assumptions / A06", "Minority share and a known deficit are different conditions", "A06", [Sources: MiningRace.catchup_bound, finite_margin_risk; InfiniteRace.ever_catchup_bound.])[
  The bound has two inputs with different meanings. The share q is the probability that the pooled attacker wins a discovery. The integer z is the actual difference between honest and attacker progress in the modeled fixed-difficulty race.

  == Identities do not determine winning share
  Splitting one attacker into many identities does not change q if their aggregate winning share stays the same. Conversely, a small number of participants could control most of the mining resource. The theorem constrains the pooled winning share, not a fraction of names or nodes.

  It is also not a coalition-resistance theorem in the mechanism-design sense. That would compare the coalition’s utility under honest behavior and coordinated deviations, including accepted rewards, fees, costs, and permitted outside gains.

  #box[
    *Illustration.* The public branch is six blocks beyond a fork while a private competing branch is five blocks beyond it. The actual gap is one. Substituting z = 6 into the bound would analyze a different starting state.
  ]

  == Weaker alternative: lower confidence in the initial gap
  If an application only knows a distribution over the gap, a conditional analysis would need to average the relevant bound over that distribution. Already tied or ahead cases need their own success convention. Deriving this hidden-progress distribution from observations is the missing work; choosing it by convenience would assume away the attack.

  If no minority condition is available, the stated exponential minority theorem cannot be invoked. The trivial probability bound 1 remains, and conservation still holds. For $q>0$ and any finite actual deficit, the checked lower bound gives positive catch-up risk within the isolated model.

  A “six confirmations” policy therefore needs an observation model and an adversarial execution experiment. It is not supplied by relabeling the variable z. Neither the node package nor the race package performs that conversion.
]

#guidepage("Primitives / R01", "Parse bounded, canonical candidate encodings", "R01", [Implemented: Encoding and Wire. Proved correspondence: WireRoundtrip. External format references: pinned Core and BIPs.])[
  A parser is a partial function
  $ P:"Bytes" -> "Option"(X times "Bytes"). $
  Success returns the decoded object and the remaining input. Failure returns no object. The Bitcoin layer implements fixed-width integers and digests, 80-byte headers, CompactSize vectors, transactions with optional witness data, and blocks.

  == Guards are part of the operation
  CompactSize encodings must be minimal. Declared vector lengths are bounded by both the configured limit and remaining bytes before list construction. Output amounts are range-checked. Witness flags and records must be appropriate. Whole candidates are capped at 4,000,000 bytes, and the exact decoder requires complete consumption and equality with re-encoding.

  #box[
    *Illustration.* The integer 1 has a one-byte CompactSize encoding. An unnecessarily longer encoding of the same number is rejected. A malicious length field does not grant permission to allocate the claimed number of elements before checking the available data.
  ]

  == Weaker alternative: structured objects without parsing
  The structured `api` accepts Lean block values directly. It is useful for protocol-level reasoning and inexpensive scenarios. It omits malformed bytes as an attack surface. The structured supply theorem still applies, but it does not establish how a network message becomes that value.

  The byte service supplies this missing layer. Its refinement theorem says encoded representable candidates produce the same state and admission reply as their structured versions. Raw malformed inputs are covered by rejection and invariant preservation.

  *Domain detail.* The parser rejects transactions with empty input lists. It is a consensus-candidate parser, not a reproduction of every deserializable but invalid Core object. It also does not implement P2P framing, peer negotiation, or message transport.
]

#guidepage("Primitives / R02", "Consume inputs in order, then create outputs", "R02", [Implemented: UTXO.applyTransaction; Locks.sequenceValid; Chain.executeTransactions. Proved: conservation and relative-lock characterizations.])[
  Input processing repeatedly removes a named coin, checks its maturity and Script predicate, and accumulates its value. Output construction preserves original indices and drops only syntactically unspendable outputs. The transaction is committed only if all checks succeed.

  A failed `Option` computation returns no replacement state; the caller retains its original state. This models atomic acceptance of the transaction, not a crash halfway through a persistent database update.

  == Lock conditions have distinct meanings
  Coinbase maturity requires $h_"created"+100<=h_"spend"$. Absolute locktime uses a strict inequality against height or the applicable time cutoff, with the implemented zero/all-final-sequence bypasses.

  Enabled relative locks use the low 16 sequence bits k. A height lock requires $h_"coin"+k<=h$; a time lock requires $t_"coin"+512k<=t$. The time values come from the specified median-time contexts. Disable/type flags and activation/version guards determine whether these conditions apply.

  #box[
    *Illustration.* A height-relative delay of 2 on a coin created at height 100 permits spending at height 102. It does not promise two particular durations of wall-clock time. A time-relative value of 2 means 1,024 seconds in the median-time comparison.
  ]

  == Weaker alternative: pure accounting
  The generic transaction evaluator accepts an arbitrary Script callback; an always-true callback removes authorization while preserving the proved amount equation. Removing maturity or changing locks would instead change executable rules and require an explicit variant and renewed proof checking.

  Same-block ordinary dependencies are supported because each transaction sees updated UTXOs. Same-block spending of newly created coinbase outputs fails maturity. An incremental implementation with crashes or partial writes would need a refinement to the atomic transition before inheriting these results.
]

#guidepage("Primitives / R03", "Hash and resource functions are explicit parameters", "R03", [Implemented: Chain.Primitives; Encoding.realize; Concrete.primitives; Scenarios.primitives.])[
  The generic block evaluator receives six functions:
  #table(columns: (1fr, 1.45fr), inset: 7pt, stroke: 0.4pt + rule,
    [Function], [Role],
    [Header hash], [Parent linkage and proof-of-work value],
    [Transaction identifier], [Names newly created outpoints],
    [Merkle root with mutation indicator], [Body commitment and duplicate-tree check],
    [Contextual Script checker], [Determines input spending success],
    [Block weight], [Supplies the body’s weight accounting],
    [Witness commitment predicate], [Checks the witness commitment rule])

  This record contains raw functions, not proof fields asserting correctness or hash injectivity. `Encoding.realize` supplies concrete serialization, hashing, Merkle, weight, and witness behavior while accepting a Script implementation. `Concrete.primitives` also supplies the implemented Script checker.

  #box[*Checked computation.* The concrete 80-byte genesis header hashes to the actual genesis digest and satisfies its proof-of-work target. This is a kernel-checked example of the concrete hashing path, not merely a supplied expected value.]

  == Weaker alternative: synthetic hashes for scenarios
  The scenario backend uses the header nonce as a small digest, a tag-derived transaction identifier, constant body commitments and weight, and permissive scripts. It makes fork and accounting examples cheap to execute without mining real hashes.

  The generic supply theorem applies to that backend too. It cannot establish mining cost, collision resistance, or ownership there. A synthetic fixture must not be presented as evidence that the same branch has valid real-world Bitcoin proof of work.

  Concrete SHA256d code and fixed vectors are useful implementation evidence. They do not by themselves prove universal hash-standard correspondence, random-oracle behavior, or any computational hardness bound.
]

#guidepage("Primitives / R04", "Script verifies a spending policy in context", "R04", [Implemented: ScriptSyntax, ScriptNumbers, ScriptHash, ScriptMachine, ScriptVerify, SigHash, Secp256k1, Concrete.])[
  The concrete checker receives the transaction, input index, corresponding coin, and the input-ordered spent-output context. It uses height and the actual candidate block hash to select flags. These inputs matter to signature messages and historical behavior.

  Supported execution paths include legacy Script, P2SH, witness-v0, and Taproot key and script paths. The implementation constructs legacy, BIP143, and BIP341/342 signature messages and executes ECDSA or Schnorr checks as appropriate. Consensus flags and optional relay-policy flags are distinct.

  == Some checks deliberately depend on the version
  Signed-magnitude Script numbers, truth conversion, conditional execution, stack operations, hashes, and locks have explicit rules. Tapscript also has minimal-IF and signature-budget rules, OP_SUCCESS behavior, and future key/leaf-version behavior.

  #box[
    *Example.* A nonempty tapscript signature for a 32-byte public key must pass the concrete Schnorr predicate in the proved recognized-key theorem. A future key type has upgrade semantics instead; treating it as an ordinary Schnorr key would change consensus behavior.
  ]

  == Weaker alternative: a policy-level ideal verifier
  For high-level authorization design, one could replace concrete signatures with an ideal rule that accepts exactly approved messages. The generic monetary theorem would still apply to the selected callback, but a new authorization theorem would be conditional on that ideal rule’s contract.

  Such a model can expose transaction-policy errors before implementing cryptography. It cannot establish the real verifier’s security by itself. Replacing the ideal rule with executable signatures needs correspondence and a cryptographic refinement argument.

  *Current boundary.* The concrete path is implemented and extensively tested. The completed Script semantics and arithmetic lemmas are narrower than a full all-input equivalence proof or a policy-level unforgeability theorem.
]

#guidepage("Primitives / R05", "Replay a candidate before adopting its state", "R05", [Implemented: Chain.replayFrom, replay; ForkChoice.submit, service; Wire.submit.])[
  Replay is a fold over the chronological candidate blocks:
  $ V([])=s_0, quad
    V(C ++ [b])="connect"(V(C),b), $
  propagating failure if any prior step failed. A competing candidate starts from the same genesis anchor. Submission replaces the node with the candidate’s replayed state only if that candidate has more cumulative work.

  #box[
    *Example.* The incumbent contains a payment to Alice. A higher-work competitor contains an incompatible payment to Bob. Full replay reconstructs Bob’s branch UTXO, so Alice’s orphaned output is not retained merely because it existed in the previous selected state.
  ]

  == A weaker tie policy already suffices for amount safety
  Keeping the incumbent on a tie is the implemented policy. An illustrative variant could choose either replay-validated equal-work branch and still preserve validation and the supply cap. It would change exact replies and selected-chain behavior. The existing policy’s named theorems should not be silently relabeled as proofs of that new implementation.

  Invalid-candidate rejection remains essential: large claimed work must not bypass replay. The work order does not compensate for accepting a block whose coinbase exceeds the allowed reward.

  == An optimized implementation needs a refinement
  Replaying whole branches is a clear theoretical reference, but repeats work. A production design would normally cache validated state and roll back with undo data when switching branches. To inherit the result, prove that such an implementation produces the same selected state and replies, or a specified relation sufficient for the desired property.

  This repo does not yet prove incremental storage, persistent recovery, moving clocks, orphan handling, or network download execution equivalent to the replay service. They remain separate implementation obligations.
]

#guidepage("Primitives / R06", "Delivery and discovery are different operations", "R06", [Implemented: Network.deliver, arena; MiningRace.advance, run; InfiniteRace.infiniteRace.])[
  The network delivery primitive takes either no message or a node/branch pair:
  $ "deliver"((i,C),N)=N[i mapsto "submit"(C,N(i))."node"]. $
  Every other node is unchanged. The environment can choose its next action based on the modeled history. There is no built-in fairness or resource price for fabricating a candidate.

  The race primitive instead samples a Boolean winner with probability q and updates a natural-number deficit. Repeating that kernel yields a finite PMF; the infinite-law construction yields a measure on whole paths.

  #box[
    *Example.* “The attacker finds a block” and “node 0 receives a candidate branch” are distinct events. A discovered block can remain private. A delivered branch can include many previously discovered blocks. Neither existing operation defines a proved conversion between these events.
  ]

  == Weaker alternative: a fixed delivery trace
  A hand-written sequence of deliveries is an instance of the arbitrary-scheduler arena. Its supply safety follows from the existing general theorem. A short synthetic trace can demonstrate a reorganization or partition without any probabilistic claim.

  A simulation of independent winners is similarly an instance of the isolated experiment, but sampled outcomes alone do not prove a universal or infinite-horizon risk bound. The recurrence and measure-theoretic arguments do that work.

  == The missing combined primitive
  A fuller model would give miners bounded hash-query actions, maintain public and private block trees, generate valid discoveries, and schedule message delivery. Strategy and observation interfaces would determine which choices can depend on hidden information.

  These capabilities must be connected to the concrete validation transition by theorems. Simply juxtaposing the current delivery arena and race kernel does not make the race bound a network consensus theorem.
]

#guidepage("Worked study / S01", "Follow a fee and a burn through one block", "study-money", [Illustrative values; proof ingredients: transaction_conservation, seedCoinbase_accounting, execution_conservation, connect_monetary.])[
  *Requirement.* A valid block may add at most its scheduled subsidy to retained value. Fees must not create extra money, and burns must not be mistaken for fees.

  Suppose the old UTXO has 20 satoshis: a mature input worth 10, plus untouched coins worth 10. An ordinary transaction spends the mature input into a retained output of 7 and an OP_RETURN output of 2. The fee is $10-(7+2)=1$.

  The block’s coinbase claims 10 satoshis. Choose an early modeled height where the subsidy is 5,000,000,000 satoshis; this deliberately small claim is permitted by the reward guard. Assume the other validation checks succeed. These are accounting numbers, not a newly mined concrete block fixture.

  #table(columns: (1.4fr, 1fr), inset: 9pt, stroke: 0.4pt + rule,
    [Quantity], [Satoshis],
    [Old retained balance], [20],
    [Ordinary retained output], [7],
    [Ordinary pruned output], [2],
    [Fee], [1],
    [Coinbase outputs, all retained], [10],
    [Final retained balance], [$10+7+10=27$])

  == Combine the equations in execution order
  The evaluator seeds the coinbase before executing ordinary transactions. Here that temporarily gives balance 30; the new coinbase cannot be spent immediately because of maturity. Ordinary execution gives
  $ 27+1+2=30=20+10. $
  In general, write c for total coinbase output value, $d_c$ for coinbase burns, f for ordinary fees, and d for ordinary burns. Then
  $ B(u')+f+d+d_c=B(u)+c, quad c<=S(h)+f. $
  Cancel the fees and discard nonnegative burns to derive
  $ B(u')<=B(u)+S(h). $

  *Proof obligation that matters.* The reward guard uses all coinbase output value, while UTXO accounting uses only retained value. Both burn terms are necessary to connect these quantities correctly.
]

#guidepage("Worked study / S02", "A valid reorganization reverses a payment", "study-reorg", [Sources: Scenarios.common, alice, bob, paidAlice, paidBob; demos/BitcoinDemo.lean; tests/test_bitcoin.py.])[
  *Requirement.* Reject two spends of the same available coin within one branch; correctly replace the UTXO when a stronger competing branch is adopted. Do not promise permanent settlement from those two facts.

  The compiled example first constructs 100 accepted post-genesis blocks. Their coinbases each claim ten satoshis using unique tags. The first coinbase, created at height 1, is mature for a spend at height 101.

  #box[
    Common prefix through height 100\\
    ↳ A₁₀₁: spend the first coin to Alice\\
    ↳ B₁₀₁: spend the same coin to Bob → B₁₀₂
  ]

  Each spend creates seven satoshis and leaves a three-satoshi fee. Both candidate branches independently replay successfully. A single branch containing both spends fails because the second transaction no longer finds the input.

  == What the node sees
  #table(columns: (1.05fr, 1.6fr), inset: 8pt, stroke: 0.4pt + rule,
    [Submission], [Result],
    [Common prefix + A₁₀₁], [Adopt; Alice’s output is present.],
    [Common prefix + B₁₀₁ + B₁₀₂], [Adopt the higher-work branch; Alice’s output disappears and Bob’s is present.])

  Full replay replaces the old branch’s effects. It does not preserve Alice’s output and then append Bob’s conflicting payment to it. The selected work increases and the monetary bound holds throughout.

  == Evidence and scope
  This long maturity-respecting trace is checked by compiled regression execution. Generic Lean replay and all-client theorems cover every accepted run. Separate small fork, partition, overpayment, maturity, and wrong-difficulty scenarios are kernel-checked propositions.

  The scenario backend uses synthetic hashes and permissive scripts. The example establishes the modeled control-flow and accounting behavior; it is not a demonstration of mining a real fork or forging a signature. The counterexample concerns unconditional finality in this model.
]

#guidepage("Worked study / S03", "An actual DSL client and the supply proof", "study-proof", [Exact excerpts: Scenarios.lean and Concrete.lean. The general proof is in ForkChoice.lean and Wire.lean.])[
  The small structured client submits one branch, submits a stronger alternative, then reads the tip. Lean supplies the authoring language; `.call` and `.pure` are the DSL constructors introduced earlier. This code is imported into the document directly from the source:

  #excerpt("Dovetail/Consensus/Bitcoin/Scenarios.lean", "def reorgProgram", "end Dovetail.Consensus.Bitcoin.Scenarios")

  *Property in mathematics.* For every byte-level client P of the concrete service, initialized at genesis,
  $ forall (n,x) in "supp"("run"(S_"concrete",P)),
    B(n.u)+S(0)<=Q. $
  This quantifies over all result types and all adaptive requests, including invalid candidates. Here is the existing Lean theorem and its complete specialization proof:

  #excerpt("Dovetail/Consensus/Bitcoin/Concrete.lean", "theorem every_program_supply", "theorem script_context")

  == Why the final proof is short
  `primitives` here is `Concrete.primitives`, which supplies the implemented hashes and Script checker. The last line instantiates the already proved byte-service theorem with those functions. It is not invoking an axiom that the desired inequality holds.

  Underneath, the proof chain is: input removal → transaction conservation → block monetary preservation → replay plus schedule → submission preservation → induction over every DSL client. Byte decoding either rejects without changing state or supplies structured blocks to that chain.

  == The local preservation step
  This complete proof splits on replay success and the work comparison. Each branch either uses the original validation witness or the new replay result:

  #excerpt("Dovetail/Consensus/Bitcoin/ForkChoice.lean", "theorem submit_validated", "theorem submit_work_monotone")

  The two excerpts use different backends intentionally: the short fork client is a synthetic scenario, while the universal theorem is about the concrete byte service. No equality between their hashes or signature behavior is asserted.
]

#guidepage("Worked study / S04", "Observed confirmations do not reveal a private branch", "study-risk", [Illustrations of the proved isolated-race bounds. A merchant-observation theorem is not implemented.])[
  *Question.* A merchant sees a payment on a public branch with several confirmations. How likely is a future conflicting branch to replace it?

  The existing race theorem answers a narrower question: starting from a known actual gap z, with IID winners and fixed difficulty, how likely is a pooled attacker to reach a tie? These inputs cannot be obtained merely by renaming a confirmation counter.

  == Compare two hidden states with the same public progress
  Let the public branch be six blocks beyond a chosen fork. In state A, the attacker has made no progress beyond that fork. In state B, it privately has five blocks. A merchant seeing only the public branch cannot distinguish these states from that observation alone.

  For the illustrative share $q=1/4$, the two actual deficits give very different upper bounds:
  #table(columns: (1.3fr, 0.6fr, 1fr), inset: 9pt, stroke: 0.4pt + rule,
    [Hidden attacker progress], [Gap z], [Ever-catch-up bound],
    [0 blocks], [6], [$1/729 approx 0.137%$],
    [5 blocks], [1], [$1/3 approx 33.3%$])

  These are upper bounds in conditional isolated-race experiments, not numerical estimates of a live payment’s reversal probability.

  == What a merchant theorem would have to quantify over
  Specify the payment and fork point, honest mining, adversarial queries and private branches, broadcast policy, delivery schedule, and the merchant’s view. Define a stopping time τ when the merchant accepts, then a measurable event that the relevant payment is absent from a later selected chain.

  One possible target shape is
  $ forall A in cal(A),
    Pr["merchant accepts and payment is later reversed"]<=epsilon(k). $
  This joint failure probability differs from conditioning on acceptance; a conditional statement would also need to control the probability of the conditioning event. The threshold k and adversary class must have operational definitions.

  The current finite and infinite walk results could become lemmas in such an analysis. They do not supply its missing observation and strategy semantics.
]

#guidepage("Open development", "What a network settlement proof still needs", "open", [These are target definitions and obligations, not completed Bitcoin results. See docs/bitcoin/BITCOIN_OPEN_OBLIGATIONS.md.])[
  Let $C_(i)(t)$ be honest node i’s selected chronological chain at time t. Let $"trim"_(k)(C)$ remove its last k blocks, and let $prec.eq$ denote prefix. Representative security targets are:

  *Common prefix.* Except on an event of probability at most ε, for the specified honest nodes and times $t<=t'$,
  $ "trim"_(k)(C_(i)(t)) prec.eq C_(j)(t'). $
  The quantifiers, time range, confirmation depth, and probability space are part of the definition.

  *Chain growth.* Over an eligible interval of length Δ, a chain gains at least a specified amount of length or work except with bounded failure probability. A length formulation might require
  $ |C_(i)(t+Delta)|-|C_(i)(t)| >= g(Delta). $
  This target must account for possible shorter but higher-work replacements and state the difficulty model.

  *Chain quality.* In each eligible length-ℓ segment of a selected honest chain, adversarially produced blocks occupy at most a specified fraction, with a stated failure bound. The model must record who produced blocks and the resource experiment behind that label.

  == Build the missing execution before asserting its security
  Define bounded hash queries, honest mining rules, adaptive coalition strategies, private block trees, and a delivery model. Prove how those actions generate branches accepted by the validator and derive the needed probability laws or bounds from that experiment. Then connect the merchant’s observations to settlement events.

  == Other properties require separate games
  Mining incentives need payoffs from accepted rewards, fees, costs, and allowed outside gains. Privacy needs explicit secrets and observable transcripts; this Bitcoin development has no transaction-privacy theorem. Authorization needs specified policies and a forgery experiment.

  Dovetail’s general strategy, observation, probability, and utility interfaces can express such requirements. Having the interfaces is distinct from having constructed the Bitcoin experiment or proved the required inequalities. Indefinite partition agreement and unconditional permanent finality remain false targets under the current allowed behaviors.
]

#guidepage("Evidence", "Know what was checked and how to reproduce it", "evidence", [Baseline evidence: VALIDATION.md, review/validation.txt, review/kernel.txt; Bitcoin audit and test sources.])[
  The Bitcoin bundle certifies 59 named requirements. At the source baseline, the full production audit covers 255 modules and 10,763 safe declarations across the repository, with only `propext`, `Classical.choice`, and `Quot.sound` as allowed logical axioms. These are repository-wide counts, not Bitcoin-only counts.

  == Kernel proofs and independent computations serve different roles
  The symbolic theorems cover their quantified domains. Independent fixtures exercise concrete algorithms against other implementations and published vectors:
  #table(columns: (1.1fr, 1.5fr), inset: 7pt, stroke: 0.4pt + rule,
    [Evidence], [Coverage at the baseline],
    [Wire fixtures], [120 Core transactions and 10 testnet blocks; parsing and hashes, not mainnet acceptance],
    [Signature messages/checks], [500 legacy sighashes, 19 BIP340 vectors, 48 OpenSSL ECDSA cases, 2 BIP143 and 7 BIP341 examples],
    [Script fixtures], [1,212 Core acceptance/rejection scenarios; no exact error-code correspondence claim],
    [Concrete UTXO integration], [15 independently generated scenarios with signed spends, mutations, fees, and replay checks])

  Finite comparisons are evidence against implementation mistakes, not universal specification-refinement proofs. Native fixture execution also relies on the compiler/runtime. The axiom audit cannot determine whether the chosen proposition expresses the intended real-world security requirement.

  == Reproduce the relevant checks
  Run one proof command at a time through the repository’s resource limiter:
  ```sh
  python3 scripts/resource_limited_run.py -- \
    python3 scripts/dovetail.py check protocols/bitcoin-consensus.json
  ```
  The full validation record gives the complete workflow. No proof sources were changed for this document.

  Build or check this PDF with `python3 scripts/build_bitcoin_guide.py` or its `--check` option. The build uses Typst 0.15.1, fixed dates, local fonts, direct source excerpts, and no downloaded packages.
]

#guidepage("Source map / 1", "Find each property in the checked source", "sources-properties", [Paths below are relative to Dovetail/Consensus/Bitcoin/. Links point to the document’s Dovetail source baseline.])[
  #set text(size: 9.4pt)
  #table(columns: (32pt, 1fr), inset: 7pt, stroke: 0.4pt + rule,
    [Family], [Files and principal declarations],
    [P01], [#btc("UTXO")[UTXO.lean]: `transaction_conservation`, `createOutputs_balance`. #btc("Chain")[Chain.lean]: `execution_conservation`.],
    [P02], [#btc("Arithmetic")[Arithmetic.lean]: `subsidy_eventually_zero`, `scheduledSupply_exact`. #btc("Supply")[Supply.lean]: `subsidyPrefix_bounded`. #btc("Chain")[Chain.lean]: `connect_monetary`, `connect_scheduled`, `replay_supply_cap`.],
    [P03], [#btc("UTXO")[UTXO.lean]: `takeCoin_absent`, `takeCoin_missing`. #btc("Scenarios")[Scenarios.lean]: `valid_reorganization`, `same_block_coinbase_rejected`.],
    [P04], [#btc("Arithmetic")[Arithmetic.lean]: `checked_pow`, `blockWork_positive`, `blockWork_antitone`, `clamp_bounds`. #btc("Chain")[Chain.lean]: `connect_header`.],
    [P05], [#btc("ForkChoice")[ForkChoice.lean]: `submit_work_monotone`, `maximum_valid_work`, `delivery_order_work_agreement`, `invalid_cannot_replace`.],
    [P06], [#btc("ForkChoice")[ForkChoice.lean]: `every_program_validated`. #btc("Concrete")[Concrete.lean]: `every_program_supply`. #btc("Network")[Network.lean]: `all_nodes_supply_cap`.],
    [P07], [#btc("Wire")[Wire.lean]: `decodeBlock_bytes`, `decodeTransaction_bytes`, `header_append`. #btc("WireRoundtrip")[WireRoundtrip.lean]: `block_append`, `transaction_append`, `decodeBlock_roundtrip`, `decodeTransaction_roundtrip`, encoding injectivity, `submit_encoded`.],
    [P08], [#btc("Sigops")[Sigops.lean]: `count_specification`. #btc("Chain")[Chain.lean]: `execution_sigops`, `connect_sigop_limit`. #btc("ScriptSemantics")[ScriptSemantics.lean]: `Evaluation.stack_bound`.],
    [P09], [#btc("ScriptSemantics")[ScriptSemantics.lean]: `runFuel_iff`, `verify_unspendable`, `tapscript_signature_checked`.],
    [P10], [#btc("SecpArithmetic")[SecpArithmetic.lean]: `powMod_eq`. #btc("SecpPrimes")[SecpPrimes.lean]: `p_prime`, `n_prime`. #btc("ModularCertificate")[ModularCertificate.lean]: bounded certificate evaluator.],
    [P11], [#btc("MiningRace")[MiningRace.lean]: `recurrence`, `harmonic`, `catchup_bound`, `all_attacker_lower_bound`, `finite_margin_risk`.],
    [P12], [#btc("InfiniteRace")[InfiniteRace.lean]: `infiniteRace_marginal`, `infiniteRace_hitWithin`, `ever_catchup_bound`, `ever_catchup_lower_bound`.])

  The common namespace is `Dovetail.Consensus.Bitcoin`; file names do not all introduce nested namespaces. Script, Wire, MiningRace, Concrete, and Network do. The names above locate declarations without pretending that every file stem is a namespace.
]

#guidepage("Source map / 2", "Models, certificates, and primary references", "sources-model", [External references consulted 23 September 2026. The model targets the pinned Core revision, not an unspecified latest release.])[
  == Repository definitions and proof boundaries
  #src("Dovetail/Protocol/Language.lean")[Dovetail/Protocol/Language.lean] defines the typed program and service semantics. #src("Dovetail/InfiniteEvents.lean")[Dovetail/InfiniteEvents.lean] supplies the general absorbing-event transfer used by the infinite race.

  #src("Dovetail/Examples/Bitcoin.lean")[Dovetail/Examples/Bitcoin.lean] contains the 59 requirements and their certificate. Some requirements are general quantified theorems; others are explicit boundary witnesses. The manifest is #src("protocols/bitcoin-consensus.json")[protocols/bitcoin-consensus.json].

  #src("Dovetail/Examples/BitcoinAssumptions.lean")[Dovetail/Examples/BitcoinAssumptions.lean] defines both raw-law premises, the two conditional deployment arguments, the satisfying reference subject, and the separately selectable packages. A01 and A05 describe the implemented packages. A02–A04 and A06 discuss other modeling/security conditions, not four additional installed packages.

  The continuing implementation guide is #src("docs/bitcoin/BITCOIN.md")[docs/bitcoin/BITCOIN.md]. Use #src("docs/bitcoin/BITCOIN_AUDIT.md")[docs/bitcoin/BITCOIN_AUDIT.md] for the rule review, #src("docs/bitcoin/BITCOIN_OPEN_OBLIGATIONS.md")[docs/bitcoin/BITCOIN_OPEN_OBLIGATIONS.md] for missing proofs, and #src("VALIDATION.md")[VALIDATION.md] for validation evidence.

  == Primary Bitcoin references
  The implementation reference is Bitcoin Core v30.0, commit
  `d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3`.

  #link("https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/consensus/consensus.h")[Core consensus constants] distinguish the serialized-size bound, weight bound, sigop cost, and coinbase maturity. #link("https://github.com/bitcoin/bitcoin/blob/d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3/src/pow.cpp")[Core pow.cpp] specifies the target and retarget procedures against which the model was developed.

  #link("https://github.com/bitcoin/bips/blob/master/bip-0068.mediawiki")[BIP68] specifies relative sequence locks and the 512-second time unit. The guide’s exact implemented rules are in Locks.lean; correspondence with every historical Core execution is not inferred from citing the BIP.

  #link("https://bitcoin.org/bitcoin.pdf")[Nakamoto, Bitcoin: A Peer-to-Peer Electronic Cash System], especially section 11, is background for the catch-up analysis. The propositions claimed here are the repository’s explicit finite PMF and infinite-path theorems. This guide does not claim the whitepaper’s merchant-observation analysis has been formalized.

  *Reading the alternatives.* Weaker contracts and future target definitions are explanatory mathematical proposals unless an entry explicitly identifies an existing theorem covering them. They are not additions to the 59-requirement certificate.
]
