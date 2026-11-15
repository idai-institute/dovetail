// Build from the repository root with Typst 0.15.1:
// typst compile --root . --creation-timestamp 1790035200 presentations/dovetail-mathematical-reference.typ presentations/dovetail-mathematical-reference.pdf
// All exposition uses mathematical notation; no external packages or assets.
#set document(title: "Dovetail by example",
  author: "Dovetail project", date: datetime(year: 2026, month: 9, day: 22),
  description: "A mathematical guide to twenty properties, ten assumptions, and ten primitives, with worked examples, weaker alternatives, and protocol proofs.")
#let ink = rgb("18313E")
#let teal = rgb("08777A")
#let muted = rgb("50616B")
#let rule = rgb("CBD9DC")
#let pale = rgb("EDF5F4")
#set page(paper: "a4", margin: (left: 45pt, right: 45pt, top: 47pt, bottom: 46pt),
  header: [#set text(size: 8pt, fill: muted)
    #grid(columns: (1fr, auto), [DOVETAIL BY EXAMPLE], [MATHEMATICAL GUIDE])
    #v(5pt)#line(length: 100%, stroke: 0.5pt + rule)],
  footer: context [#set text(size: 8pt, fill: muted)
    #line(length: 100%, stroke: 0.5pt + rule)#v(5pt)
    #grid(columns: (1fr, auto), [Source baseline · d5ff0777f78b], [#counter(page).display("1")])])
#set text(font: "DejaVu Sans", size: 11pt, fill: ink, lang: "en")
#set par(justify: false, leading: 0.46em, spacing: 0.7em)
#set heading(numbering: none)
#show heading.where(level: 1): set text(size: 24pt, weight: "bold", fill: ink)
#show heading.where(level: 2): set text(size: 15pt, weight: "bold", fill: ink)
#show math.equation: set text(font: "New Computer Modern Math", size: 12.5pt)
#show math.equation: set block(above: 9pt, below: 9pt)
#show raw: set text(font: "DejaVu Sans Mono", size: 8pt)
#let small(body) = text(size: 8.8pt, fill: muted, body)
#let box(body) = block(width: 100%, inset: 12pt, radius: 3pt, fill: pale, body)
#let section(kicker, title, id: none) = {
  text(size: 9pt, weight: "bold", fill: teal, tracking: 0.65pt, upper(kicker))
  v(4pt)
  if id != none { [#heading(level: 1, title)#label(id)] } else { heading(level: 1, title) }
  v(8pt)
}
#let example-titles = (
  P01: "A transfer preserves the total balance",
  P02: "A countdown terminates only if it gets scheduled",
  P03: "One authorization and two acceptances",
  P04: "Three replicas decide at different times",
  P05: "Exchange an asset and payment together",
  P06: "A treasury payment moves money without creating it",
  P07: "A lost reply causes a retry, not another payment",
  P08: "A hidden key makes both ciphertext laws equal",
  P09: "One faulty replica sends conflicting messages",
  P10: "Two bidders coordinate to lower the price",
  P11: "A second-price bidder cannot improve by lying",
  P12: "Noisy bits give likelihood ratios of 3 and 9",
  P13: "Persistence alone permits conflicting final values",
  P14: "Completing one request can leave another waiting",
  P15: "A fee or better outside option changes participation",
  P16: "Two smaller bids beat one larger bundle bid",
  P17: "A half-size voter group can justify half the budget",
  P18: "Conflicting messages must reach the verifier",
  P19: "Count 28 logical messages, then identify exclusions",
  P20: "An audit counter is invisible to the payment client",
  A01: "Wrong credits and forgotten keys violate the contract",
  A02: "Correct transfers cannot fix a wrong initial total",
  A03: "A bidder may change its report, not another’s",
  A04: "Two groups of five among seven share an honest member",
  A05: "Constant replies can still leak through timing",
  A06: "Reusing one random bit reveals a secret",
  A07: "A message arrives, but still needs CPU time",
  A08: "Changing code, data, or version breaks different rules",
  A09: "A higher version can still contain tampered data",
  A10: "Side payments turn a losing deviation into a gain",
  R01: "A payment returns a Boolean; a query returns balances",
  R02: "A random transfer has two outcomes, not their average",
  R03: "Remember the request key across a lost reply",
  R04: "Separate sending, waiting, delivery, and processing",
  R05: "Altered messages fail; repeated authentic ones pass",
  R06: "Only the first caller can replace version 4",
  R07: "A saved value can be authentic and out of date",
  R08: "Guessing a channel number does not grant access",
  R09: "A parent waits until its child returns 42",
  R10: "Replace “pay and read” with two lower-level calls",
)
// Companion pages for each assumption and primitive.
#let alternatives = (
  A01: (
    title: "A payment service may refuse extra requests safely",
    kind: "Alternative protocol · weaker conformance",
    body: [
      Exact handler equality is stronger than conservation needs. Consider a payment server that may return “busy” without changing state, even when the reference handler would accept. Its implementation no longer equals the reference handler on every call.

      #heading(level: 2)[Permit a correct transition or a harmless refusal]
      Keep the reference payment handler H, its balance checks, and the durable successful-key set. For payment request c in state s, allow any next-state/reply distribution K satisfying
      $ "supp"(K(c,s)) subset.eq {H(c,s),(s,"false")}. $
      False still means “this call made no new transfer.” Balance queries follow their original rule. The server can choose whether to refuse using load, local policy, or random choices; it cannot debit the wrong amount or forget successful keys.

      Starting at $(10,0,emptyset)$, three calls with key 7 and amount 3 can produce:
      #table(columns: (1fr, 1fr, 1fr), inset: 8pt, stroke: 0.4pt + rule,
        [Call], [Reply], [State afterward],
        [First attempt: busy], [false], [$(10,0,emptyset)$],
        [Retry: accept], [true], [$(7,3,{7})$],
        [Retry again: used key], [false], [$(7,3,{7})$])

      #heading(level: 2)[Both allowed branches preserve the invariant]
      A reference step preserves the balance total and never removes a successful key. A refusal preserves the whole state. Therefore their union also preserves both properties, regardless of how the server selects branches. Induction covers arbitrary call sequences.

      This is a local transition contract, not an assumption that the final execution is already safe. It admits more implementations than exact equality and still exposes concrete obligations for every branch.

      #heading(level: 2)[Completion now needs an additional premise]
      Conservation and replay resistance survive. The exact reply distribution changes, and a server that returns busy forever meets this weaker contract. To prove eventual success for an eligible request, add a condition ensuring it eventually takes the successful branch.
    ],
    basis: [Illustrative payment variant. The general invariant-lifting theorem is [I]; this variant is not an additional checked protocol.],
  ),
  A02: (
    title: "Different starting balances can satisfy the same invariant",
    kind: "Alternative protocol · weaker initialization",
    body: [
      Instead of requiring one exact initial state, require only the condition used by the proof. A transfer service can preserve ten units even if it does not know in advance how the ten units are divided between the accounts.

      #heading(level: 2)[Initialize anywhere inside the invariant]
      For state $s=(b_p,b_q,H)$, let
      $ I(s) := b_p>=0 and b_q>=0 and b_p+b_q=10. $
      Permit any initial distribution $mu_0$ satisfying
      $ forall s in "supp"(mu_0), I(s). $
      This replaces equality with the single reference state $(10,0,emptyset)$. The payment transition is unchanged: check the key and balance, then move money and remember a successful key atomically.

      #table(columns: (1fr, 1fr, 1fr), inset: 8pt, stroke: 0.4pt + rule,
        [Allowed start], [Pay 3 using fresh key 7], [Total afterward],
        [$(10,0,emptyset)$], [$(7,3,{7})$], [10],
        [$(6,4,emptyset)$], [$(3,7,{7})$], [10],
        [$(2,8,emptyset)$], [Rejected; state unchanged], [10])

      #heading(level: 2)[The induction needs the predicate, not a specific tuple]
      The proof begins with I, rather than a particular balance split. Every accepted transfer subtracts and adds the same amount; every rejected transfer leaves the state alone. Hence every reachable state satisfies I from any allowed start, including a random choice among these starts.

      This is a protocol for moving already distributed funds. It does not require all funds to start in one treasury account.

      #heading(level: 2)[Initial entitlements and old requests still need a specification]
      Conservation alone does not prove that each account began with the amount it was owed. An arbitrary initial H could also reject a request that never actually succeeded. To prove correct entitlements or replay protection across a previous deployment, constrain those fields using the relevant history.

      The weakening preserves an invariant from time zero. It is not a recovery theorem for states already violating I: a starting total of 9 remains outside this contract.
    ],
    basis: [Illustrative initialization family; [I] already states invariant lifting for every supported initial state satisfying the predicate.],
  ),
  A03: (
    title: "An open bulletin board can accept anonymous publishers",
    kind: "Alternative protocol · no authenticated publisher membership",
    body: [
      A bulletin board whose purpose is to collect submitted strings need not know who submitted each one. Remove fixed, authenticated publisher identities. Keep two correct board replicas, A and B, that store finite sets of strings and exchange their contents.

      #heading(level: 2)[Merge by set union, without counting identities]
      A submission of m updates $S<-S union {m}$. Receiving another replica’s set M updates
      $ S<-S union M. $
      Anyone may submit; no voting weight or per-person quota is attached to an identity. Publishers may create extra names without gaining extra influence over whether an already present string is present.

      Suppose A receives “red” and B receives “blue.” Their states are initially ${"red"}$ and ${"blue"}$. After exchanging sets, both hold ${"red","blue"}$. Submitting “red” a hundred times leaves the same set.

      #heading(level: 2)[Convergence follows from the merge operation]
      Union is associative, commutative, and idempotent:
      $ (X union Y) union Z=X union (Y union Z), $
      $ X union Y=Y union X, quad X union X=X. $
      Therefore reordering and duplicating the same submissions does not change the final set. If only finitely many strings are submitted and every string accepted at either correct replica eventually reaches the other, both eventually hold the union of those submissions.

      The publisher population is open; the correct replicas and their eventual exchange remain part of the model. With submissions continuing forever, use per-string eventual propagation rather than promise one permanently final set.

      #heading(level: 2)[Anonymous collection does not establish provenance or fairness]
      The protocol proves duplicate-insensitive collection and conditional convergence. It does not prove that a statement is true, that Alice authored it, or that each human gets one vote. Spam may exhaust resources unless a separate admission or resource policy is added.

      Thus removing identity assumptions is useful when the required result depends on the submitted content as a set, rather than on the number or authority of its authors.
    ],
    basis: [Illustrative set-union protocol and elementary proof on this page; no repository certificate is claimed for this construction.],
  ),
  A04: (
    title: "Unanimous approval needs only one honest signer for safety",
    kind: "Alternative protocol · weaker fault threshold",
    body: [
      The broadcast protocol uses $n>3f$ to obtain both agreement and useful progress despite faulty participants. A different protocol can retain agreement with only one honest signer if it is willing to wait for everyone’s endorsement.

      #heading(level: 2)[Accept only a complete set of endorsements]
      Fix n signer identities and one session identifier k. Every honest signer endorses at most one value for k and remembers that choice. A receiver accepts v only with independently verifiable endorsements from all n signers:
      $ "accept"(k,v) => forall i in N, "endorsed"(i,k,v). $
      Retain unforgeable endorsement provenance, fixed membership, and persistent honest signing rules. Weaken the fault requirement to $|F|<n$: at least one signer remains honest. Verifiable certificates are an explicit building block here.

      #heading(level: 2)[One honest signer prevents conflicting complete certificates]
      Suppose certificates for v and w both exist. Every signer appears in both, including some honest h. That signer endorsed both values for the same session. Its one-value rule implies $v=w$.

      For $n=4$, let B, C, and D all be faulty. Honest A endorses 7. A complete certificate for 7 can exist, but a certificate for 8 would require A’s endorsement too. The three faulty signers cannot create it by repeating their own signatures.

      #heading(level: 2)[A single withholding signer can stop completion]
      If D refuses to endorse anything, no complete certificate forms. Agreement still holds, but eventual acceptance is no longer guaranteed against the permitted faults. The protocol is useful for decisions that require unanimous authorization, where refusing approval is meant to block the operation.

      This is not a way to obtain the broadcast contract under a smaller honest population. It changes the progress requirement and makes its authentication needs explicit. If all n signers are faulty, even the safety argument loses its honest common witness.
    ],
    basis: [Illustrative unanimous-certificate protocol. Honest-intersection reasoning is developed in [Q]; provenance interfaces are in [PR].],
  ),
  A05: (
    title: "A bounded extra disclosure gives a weaker privacy guarantee",
    kind: "Alternative protocol · quantitatively bounded leakage",
    body: [
      A useful privacy statement still needs to account for everything the observer sees. What can be weakened is the rule that no extra secret-dependent information is exposed. Replace it with a specified probability of extra disclosure and include that disclosure in the output model.

      #heading(level: 2)[Add an explicit disclosure flag to the noisy survey]
      Let Y be randomized response: it equals the secret bit b with probability $3/4$. Independently choose a flag that is set with probability η, where $0<=eta<=1$. Publish $(Y,Z)$, where Z is b when the flag is set and the symbol $bot$ otherwise. Here $bot$ means “no debug value.”

      The normal answer remains useful, but the protocol sometimes releases the exact secret. The resulting privacy cost can be calculated from the complete output distribution.

      #heading(level: 2)[Separate ordinary outputs from the disclosure branch]
      For any event B in the full output space, let $B_0={y:(y,bot) in B}$. Write $R_b$ for the randomized-response law and $D_b$ for the disclosure-branch law. Then
      $ L_b [B]=(1-eta) R_b [B_0]+eta D_b [B]. $
      Since $R_b [B_0]<=3 R_(b') [B_0]$ and $D_b [B]<=1$,
      $ L_b [B]<=3(1-eta)R_(b') [B_0]+eta<=3L_(b') [B]+eta. $
      Thus the complete view satisfies $(ln 3,eta)$ differential privacy rather than the original pure $(ln 3,0)$ guarantee.

      #heading(level: 2)[A one-percent disclosure requires additive slack]
      Take $eta=1/100$. Event “Z is 1” has probability $1/100$ when $b=1$ and zero when $b=0$. No finite multiplicative factor alone covers that event; δ must be at least $1/100$ for this direction.

      The new boundary permits additional leakage with an explicit bound. It still excludes unspecified logs, timing channels, or outputs. Completely abandoning a faithful observation model cannot support a claim about the observer’s full information.
    ],
    basis: [Illustrative leakage calculation using the definition [PV] and randomized response [RR]; no new Lean privacy certificate is claimed.],
  ),
  A06: (
    title: "A survey can tolerate uncertain random bias",
    kind: "Alternative protocol · bounded rather than exact randomness",
    body: [
      Exact $3/4$ randomized response is convenient, but an exact probability is not always necessary. Suppose each private answer reports the true bit with some probability q known only to lie in an interval:
      $ 2/3<=q<=4/5. $
      q may depend on the input and earlier public history, provided the bound holds after every history at which another answer is released. The random choices themselves remain hidden.

      #heading(level: 2)[Use a probability interval as the service contract]
      For either secret bit, the probability of each particular output is between $1/5$ and $4/5$. Consequently, for a fixed history h and either output y,
      $ Pr[Y=y ∣ b,h] <= 4 Pr[Y=y ∣ b',h]. $
      The largest numerator is $4/5$ and the smallest denominator is $1/5$. Summing this inequality over output events proves pure differential privacy with $epsilon=ln 4$.

      Accuracy is at least $2/3$, because the probability of the truthful answer is q. These are interval guarantees; the proof never needs to discover the actual q.

      #heading(level: 2)[A concrete biased source changes the privacy bound]
      With $q=4/5$, event “answer 1” has probability $4/5$ for secret 1 and $1/5$ for secret 0. Its ratio is 4. The protocol satisfies the new bound, but the old ratio bound of 3 is false.

      After k admitted answers, the per-history bounds compose to $k ln 4$ under the stated complete-view and budget rules. This argument also permits certain correlated choices, but only when their conditional probabilities satisfy the interval after every attainable history.

      #heading(level: 2)[Marginal bounds alone are insufficient]
      A reused hidden seed can make each answer look well distributed in isolation while the pair reveals the secret, as in the preceding example. The weaker assumption is a bound on each next conditional distribution, not merely on a collection of single-call histograms.

      We have traded exact accuracy and the tighter $ln 3$ budget for robustness to a specified range of sampler behavior. A public seed or an input-dependent timing leak is still outside this contract.
    ],
    basis: [Illustrative robust sampler contract. Privacy definitions and conditional composition are [PV] and [DP].],
  ),
  A07: (
    title: "Broadcast agreement survives an unfair schedule",
    kind: "Existing protocol · fairness removed from safety",
    body: [
      Reliable broadcast is already an example of a protocol with separate safety and progress premises. Keep the authenticated transition rules, persistent honest slots, and fault threshold. Drop eventual message delivery and fair local processing.

      #heading(level: 2)[Run the same protocol under arbitrary delays]
      Use the ECHO and READY rules from the broadcast study. With four participants and at most one fault, three ECHOs can trigger READY and three READY senders can justify delivery. “Delivery” here is the protocol’s final acceptance, not network receipt.

      Schedule enough messages for honest A to accept 7. The scheduler then stops delivering messages to honest B. B may remain undecided forever. The execution is unfair but still follows the transition rules.

      #heading(level: 2)[Agreement uses message evidence, not timely delivery]
      If another honest participant ever accepts a value w, its decision requires enough authenticated READY support. The honest-intersection and earlier-READY arguments force that support to trace back to the same unique ECHO value. Therefore $w=7$.

      More generally, the safety claim remains
      $ forall rho in cal(R), forall i,j in H, forall t,u,v,w, $
      $ d(rho(t),i)="some"(v) and d(rho(u),j)="some"(w) => v=w. $
      Here $cal(R)$ includes unfair schedules. No eventual-delivery premise is used in that argument.

      #heading(level: 2)[Correct decisions remain possible, but waiting can be permanent]
      Safety applies both to productive runs and to runs that stop making progress. The protocol can process whatever evidence arrives without risking a conflicting honest decision. It cannot promise that every honest participant decides, that B eventually follows A, or that any deadline is met.

      This distinction is useful when a service must preserve correctness during an outage and resume when communication returns. Resumption still needs the appropriate future delivery and processing conditions; the safety theorem alone does not supply them.
    ],
    basis: [Existing result: cross_time_agreement and the agreement field of Correct in [B] omit Fair. The progress fields explicitly require it.],
  ),
  A08: (
    title: "Replication can tolerate a tampered component",
    kind: "Alternative trust placement · some components may be faulty",
    body: [
      A protocol need not assume every participating machine resists code and data tampering. It can instead treat compromised machines as Byzantine participants and place its guarantee on the remaining honest machines.

      #heading(level: 2)[Replace one protected machine with four participants]
      For a replicated broadcast decision, use four participants A, B, C, and D and allow at most one to be compromised. Each has a distinct authenticated identity. Compromising D permits arbitrary behavior under D’s identity; it does not permit forging A, B, or C.

      Suppose D’s code is replaced and its memory edited so it sends READY(red) to A and READY(blue) to B. It can also withhold messages or replay its own messages. These behaviors are already inside the Byzantine action model.

      #heading(level: 2)[Honest replicas check evidence rather than trust D’s state]
      The threshold is $n=4>3f=3$. A set of three READY senders contains at least two honest identities. The broadcast proof shows that all honest READY messages in one session support the same value, and hence all honest accepted outputs agree.

      Under eventual honest-message delivery and fair local processing, an honest valid source also makes every honest participant accept its input. D cannot block this by refusing to cooperate: the three honest participants can supply the required thresholds.

      #heading(level: 2)[Integrity is distributed, not eliminated everywhere]
      The remaining machines must execute their rules correctly and retain their one-value slots. Authentication and the one-fault bound are essential. If D can rewrite all replicas, forge their identities, or reset an honest signer’s session state outside the model, the argument does not apply.

      This design tolerates tampering with a component instead of assuming that component is untamperable. It uses additional replicas and a bounded-fault assumption in exchange. It proves an agreement/progress contract for honest outputs, not that D’s private data remains secret or that a physical machine meets the fault model.
    ],
    basis: [Application of the existing Byzantine broadcast contract [B] to a component-tampering scenario, conditional on the attacks fitting that model.],
  ),
  A09: (
    title: "Immutable downloads do not need a fresh server snapshot",
    kind: "Alternative protocol · no server rollback resistance",
    body: [
      Rollback is dangerous when a past action must stay remembered. A read-only protocol for immutable data can avoid that requirement: returning the same old authorized value is still correct.

      #heading(level: 2)[Bind each download to an immutable release and chunk]
      A publisher authenticates at most one payload v for each key $k=("release", "chunk")$. Clients fix the release they want and check provenance using the publisher’s uncompromised identity. A cache replies with an authenticated $(k,v)$ or says it lacks that chunk.

      In the ideal provenance model from R05, acceptance requires an issued record. Publisher immutability says
      $ "issued"(k,v) and "issued"(k,w) => v=w. $
      The cache’s local state may revert to any older snapshot. The client’s chosen release and trusted verification key are outside that rollback power.

      #heading(level: 2)[Restoring a cache loses availability, not content correctness]
      For release 42, suppose chunk 7 is “ABC” and chunk 8 is “DEF.” A cache first stores chunk 7, then stores both. Restoring the first snapshot makes chunk 8 unavailable again, but its answer for chunk 7 remains the same authenticated “ABC.”

      For any accepted reply, provenance identifies an issued payload for that exact key. Since only one payload was issued for the key, it is the intended immutable value. The proof does not use the age of the cache snapshot, a monotone counter, or a persistent record of previous downloads.

      Repeating a read has no payment effect or privacy-budget consumption. Duplicate downloads are harmless for the specified content-integrity property.

      #heading(level: 2)[“This release’s contents” differs from “the latest release”]
      The protocol does not determine which release is newest, enforce revocation, or promise that a cache will answer. Those require freshness or availability mechanisms. A client can retry another cache, but eventual success still depends on some copy remaining reachable.

      This removes rollback resistance from the serving cache by choosing immutable reads as the operation. Applying the same argument to a mutable balance, successful-payment set, or query budget would be incorrect.
    ],
    basis: [Illustrative immutable-read protocol using the provenance abstraction [PR] and the rollback distinction [HW].],
  ),
  A10: (
    title: "Posted prices need preference orderings, not one payoff formula",
    kind: "Alternative protocol · weaker utility specification",
    body: [
      A fixed-price service can make its recommended choice optimal without assuming every user’s utility is exactly value minus payment. Give each user two independent options: receive service for price 6, or decline and pay zero. Assume enough capacity for independent choices, no side payments, and that each user cares only about its own outcome.

      #heading(level: 2)[Ask which of two complete outcomes the user prefers]
      Let A denote accepting the offer and D declining. The user has arbitrary utilities $U_i (A)$ and $U_i (D)$, incorporating its fees, inconvenience, or other private costs. The protocol recommends the preferred option:
      $ sigma_i in arg max_(o in {A,D}) U_i (o). $
      It delivers and charges exactly the selected option. This requires the actual preference ordering over those outcomes to be represented correctly; it does not impose the particular equation $U_i (A)=v_i-6$.

      A user with service value 9 and no extra cost may have utilities $(3,0)$ and accept. A user with the same value but participation cost 4 has utilities $(-1,0)$ and declines. Both follow the same “choose your preferred option” rule.

      #heading(level: 2)[Every alternative choice is already in the comparison]
      A unilateral deviation can only choose A or D, both included in the maximum. Under expected-utility evaluation, a randomized deviation averages those two utilities and cannot exceed their maximum. Other users’ reports cannot change these two outcomes, so the recommended choice is dominant.

      The proof works for any numerical utilities with the same ranking. It does not need to estimate or elicit the numerical value of service.

      #heading(level: 2)[Fewer economic conclusions follow from fewer utility details]
      The offer does not maximize welfare for a shared scarce resource, reveal each user’s exact value, or automatically resist outside bribes. If another user’s outcome affects i’s utility, or side payments change the outcome being evaluated, enlarge the model.

      A theorem about profitable deviations still needs a preference model. If only conservation, authentication, or agreement is required, those properties can instead be proved against arbitrary permitted behavior, without any utility assumption.
    ],
    basis: [Illustrative posted-price protocol and dominance argument. Economic comparison definitions are in [G].],
  ),
  R01: (
    title: "A stateless function supports quotes but cannot remember payment",
    kind: "Weaker primitive · no persistent service state",
    body: [
      Remove mutable service state while retaining typed requests and replies. A deterministic stateless service assigns a reply f(c) to each request c:
      $ forall c in C, f(c) in R(c). $
      Equivalently, it is a stateful service whose state space is the singleton ${star}$: there is only one state to carry between calls.

      #heading(level: 2)[Compute a public quote directly from the request]
      Consider a quote service for a fixed price schedule. A request for a items returns $"quote"(a)=2a+1$. Requests for 3 and 5 items return 7 and 11; retrying the first request again returns 7.

      The protocol can guarantee that the displayed quote equals the published formula. There is no update to preserve, and the result depends only on the current request. A client may still branch on replies or call the function repeatedly.

      #heading(level: 2)[The restricted primitive embeds in the stateful one]
      Its handler is
      $ K_c (star)=delta_((star,f(c))). $
      This supplies the full call semantics using one unchanging state. Thus stateless evaluation is a genuine special case of typed stateful calls; it removes storage capability rather than adding a new source of faults.

      #heading(level: 2)[A repeated request is indistinguishable from the first]
      Suppose “pay 3 using key 7” should succeed once and reject later. With no state and the same request, f must return the same answer each time. It cannot determine whether an earlier call already caused a transfer.

      The client could carry a token, but a copyable token can be replayed unless some additional component remembers consumption or provides a stronger one-use guarantee. That component would restore the missing capability.

      Use the weaker primitive for reproducible calculations, public validation, or immutable lookup. Stateful balances, mutable budgets, and successful-request ledgers need an additional state-bearing service.
    ],
    basis: [Illustrative restriction of [LANG] to a singleton state. No new implementation or certificate is claimed.],
  ),
  R02: (
    title: "Deterministic programs have no private random choice",
    kind: "Weaker language fragment · point masses only",
    body: [
      Restrict every sample to a point mass: $p=delta_z$ for a chosen z. Calls and continuations remain, but the program cannot obtain a private random choice from this primitive.
      $ delta_z >>= k = k(z). $
      The sampling step therefore reduces to taking one known branch. This is a restriction in expressive power; deterministic programs are still included in the full probabilistic language.

      #heading(level: 2)[The retrying payment client needs no randomness]
      The program “pay 3 using key 7; retry key 7; read balances” can execute deterministically. From funds 10 it returns $(7,3)$, and the handler’s invariant proves conservation. Random sampling was never needed for this property.

      More generally, deterministic guards, fixed tie orders, and fixed-price service choices remain expressible. Removing sampling does not prevent stateful control flow or branching on service replies.

      #heading(level: 2)[A deterministic disclosure cannot imitate noisy answers]
      Let a deterministic survey output f(b). If $f(0)!=f(1)$, choose event $B={f(0)}$. Then
      $ Pr[f(0) in B]=1, quad Pr[f(1) in B]=0. $
      Differential privacy would require $1<=exp(epsilon) dot 0+delta$. For $delta<1$, this is impossible for any finite ε.

      If instead $f(0)=f(1)$, the output is perfectly private but says nothing distinguishing the two secret bits. For a deterministic bit-valued answer, it is wrong on one of them, so it cannot achieve the noisy survey’s per-input $3/4$ accuracy.

      #heading(level: 2)[Randomness could be supplied elsewhere, but must be modeled]
      A client restricted to deterministic syntax can still call a randomized service if one is available. That moves the source of randomness into another primitive. The impossibility calculation concerns a completely deterministic released-output rule, not every program lacking a local sample instruction.
    ],
    basis: [Illustrative deterministic sublanguage of [LANG]; the privacy distinction follows directly from [PV].],
  ),
  R03: (
    title: "A memoryless responder handles each message afresh",
    kind: "Weaker primitive · no retained private memory",
    body: [
      Replace memory space $M_i$ by a singleton and give the controller only the current message as its view. Its choice rule becomes
      $ k_i:Theta_i times O_i -> cal(D)(A_i). $
      Private input is fixed across activations. No mutable field records what happened earlier. The restriction on the view matters: if the entire history were supplied on each activation, the controller could reconstruct much of the supposedly missing memory.

      #heading(level: 2)[A ping responder is a complete memoryless protocol]
      On receiving ping(k), emit pong(k). A responder handling ping(7), then ping(8), then ping(7) emits pong(7), pong(8), pong(7). It needs no earlier-message record.

      Each response has the key of the currently observed request. This local correspondence property follows from the one transition rule. Duplicate responses are acceptable for this protocol; its contract does not promise a first-time-only effect.

      #heading(level: 2)[Equal views force the same action distribution]
      Compare a first occurrence of ping(7) with a later identical occurrence. Both give the same pair $(theta_i,o)$ to the controller, so both produce the same distribution $k_i (theta_i,o)$.

      A specification requiring “always act on the first occurrence and always suppress the second” demands different behavior in these indistinguishable cases. This reactive interface cannot enforce that specification by itself.

      A random action does not create a reliable first-occurrence test. The protocol still lacks a record linking the two activations. A stateful service can supply that record, but then the overall system is no longer memoryless.

      #heading(level: 2)[Use reactive components when the caller handles retries]
      A pure query responder or repeatable acknowledgment service can use this weaker controller. A participant that must remember its generated request key, a prior commitment, or a shared coalition choice needs a richer view or retained memory.
    ],
    basis: [Illustrative restriction of private-memory controller semantics [PROC], with an explicit current-message observation boundary.],
  ),
  R04: (
    title: "A cooperative scheduler switches only at yield points",
    kind: "Weaker scheduling interface · fewer possible interleavings",
    body: [
      Replace arbitrary single-step scheduling by cooperative execution: the current task keeps running until it returns, blocks, or explicitly yields. The scheduler then chooses another runnable task.

      This interface offers less control over where to interleave tasks. It is weaker as a scheduling language, but its restriction is a stronger assumption about the environment. It does not expose the program to more hostile scheduling.

      #heading(level: 2)[Two increments work when neither can be interrupted]
      Shared counter x starts at 0. Each task performs the following local operations without a yield between them:
      $ r<-"read"(x); quad "write"(x,r+1); quad "yield". $
      With cooperative switching, A reads 0 and writes 1 before B starts. B then reads 1 and writes 2. Running B first gives the same final counter 2.

      The guarantee follows by treating each non-yielding block as one indivisible interval of this execution model. It assumes reads and writes do not themselves cause a scheduling switch.

      #heading(level: 2)[A more expressive scheduler reveals the lost update]
      A scheduler allowed to switch after each operation can choose:
      #table(columns: (1fr, 1.5fr), inset: 8pt, stroke: 0.4pt + rule,
        [Step], [Effect],
        [A reads x], [A stores local value 0.],
        [B reads x], [B stores local value 0.],
        [A writes 1], [Shared x becomes 1.],
        [B writes 1], [Shared x remains 1.])
      The final value is 1, not 2. A proof covering only cooperative schedules would miss this execution.

      #heading(level: 2)[Less scheduling expressiveness narrows the proof’s scope]
      Cooperative scheduling is enough for a runtime whose contract really enforces these yield boundaries. To handle arbitrary preemption, protect the update with an atomic operation or another correctly modeled synchronization protocol.

      A task that never yields can also prevent others from running. Eventual progress remains a separate premise about the tasks and scheduler.
    ],
    basis: [Illustrative scheduler restriction relative to [AS] and [CON]. No preemptive-safety theorem is claimed from the restricted example.],
  ),
  R05: (
    title: "Unverified messages carry content but no trustworthy sender",
    kind: "Weaker primitive · sender names may be forged",
    body: [
      Replace authenticated provenance by a message channel carrying arbitrary pairs $(k,m)$, where k is merely a claimed sender name. The receiver may parse the fields, but the interface gives no implication from acceptance to a genuine issuance event.

      #heading(level: 2)[A syntactically valid name is not an endorsement]
      A weak acceptance rule might be
      $ "accept"(k,m) <=> "wellFormed"(k,m). $
      Both $("Alice","pay:7:3")$ and a forged pair with the same claimed sender can pass. Every authentic message is still an allowed input, but the primitive now permits fabricated ones too. Its provenance guarantee is weaker.

      The original implication
      $ k in.not F and "Verify"(k,m) => "issued"(k,m) $
      no longer follows. The forged payment is a direct counterexample to using the sender field as authorization.

      #heading(level: 2)[An anonymous collection board can still use the channel]
      Use the open board from A03. On a syntactically valid submission m, insert m into a set. When replicas exchange sets, merge by union. A submission claiming “Alice” can be stored as content, but the protocol attaches no claim that Alice authored it.

      The convergence proof depends on union and eventual propagation of accepted contents, not on their origin. For example, “red” and “blue” reach the same final set in either arrival order, including when both were sent by one anonymous actor.

      #heading(level: 2)[Keep claims about content processing separate from authority]
      This primitive can support parsing, duplicate-insensitive collection, or content-based calculations. It cannot by itself support signed approvals, per-identity voting, or a payment rule authorizing Alice’s account merely from the name Alice.

      Adding a checked authentication token would place the missing provenance rule in another layer. An ordinary checksum only checks accidental corruption against its stated model; an attacker able to rewrite both message and checksum can still supply a forged name.
    ],
    basis: [Illustrative weakening of the ideal provenance contract [PR]. The anonymous board is the worked construction in A03.],
  ),
  R06: (
    title: "Blind atomic writes do not reject an outdated update",
    kind: "Weaker storage primitive · read and write without version checks",
    body: [
      Keep individually atomic reads and writes, but remove the expected-version comparison. The weaker register exposes
      $ "read"(x)=(x,x), quad "write"(x,y)=(y,()). $
      Each call sees or replaces one complete value. There is no operation saying “replace it only if nobody has changed it since my read.” The unit reply $()$ carries no result beyond completion.

      #heading(level: 2)[A single writer can publish a measurement]
      A sensor writes 20, then 21. A reader whose read occurs after the second write and before the next write receives 21. This follows directly from the register transition. Only the sensor writes; readers do not perform dependent updates.

      The primitive is sufficient for this last-written-value contract. It does not promise that the measurement is recent in wall-clock time: the sensor may stop producing new values.

      #heading(level: 2)[Two read-modify-write clients can lose an increment]
      Start with x = 0. A and B both read 0, independently compute 1, and both write 1. All four calls obey the primitive’s rules, yet the final value is 1.

      With a versioned update, both might read version 4, but only the first replacement expecting 4 succeeds. The second sees a changed version and must retry or report failure. A separate read followed by an unchecked write does not provide that one-step guard.

      #heading(level: 2)[Use a narrower access pattern or add synchronization]
      One writer avoids this particular competition. Multiple clients can also route updates through one correctly operating server, which serializes complete operations. That server supplies an extra protocol and its own availability assumptions.

      The comparison removes the guarded-update capability while retaining atomic single accesses. It does not claim that every possible higher-level protocol over read/write storage is impossible; it shows why the naive replacement fails to implement the same concurrent update contract.
    ],
    basis: [Illustrative read/write alternative to the version-bound operation [ST] and ideal register [HW].],
  ),
  R07: (
    title: "Authenticated plaintext snapshots reveal their payloads",
    kind: "Weaker primitive · more information is exposed",
    body: [
      Keep the rule that a restored snapshot must be one genuinely saved before, but expose its payload in plaintext. This retains snapshot authenticity while weakening the information-hiding boundary.

      #heading(level: 2)[Preserve the state transitions and enlarge the leakage]
      Saving y still updates $(x,L)$ to $(y,y::L)$, and restoring y still succeeds only when $y in L$. The original primitive reports snapshot count and a success bit. The weaker version additionally reveals the payload on a save and the resulting current payload on a restore.

      An observer can discard that extra field to recover the old declared leakage. The converse is not generally possible: a count does not determine which value was saved. This is a loss of secrecy, with the same allowed state changes.

      #heading(level: 2)[Public configuration backups can still check authenticity]
      Suppose a public configuration value 0 is saved, followed by value 1. Either authenticated snapshot can later be restored; an invented value 2 is rejected. Publishing the configuration values does not violate a requirement that those values are already meant to be public.

      The authenticity proof is unchanged: save inserts a value in L, and restore only selects a member of L. Authentic rollback is still allowed, so this primitive does not decide which public configuration is current.

      #heading(level: 2)[A secret save becomes directly distinguishable]
      Compare a save of bit 0 with a save of bit 1 from states having the same snapshot count. Looking only at ordinary save leakage, the original interface reports the same new count and success flag. The plaintext version instead reveals 0 versus 1; event “the payload is 1” has probabilities 0 and 1.

      This comparison concerns direct payload disclosure. It does not assert full secrecy for the original restore interface: chosen restore attempts can reveal whether a guessed value belongs to the saved list through the success bit. A complete privacy theorem must account for those probes too.

      The weaker primitive suits data whose origin matters but whose contents are public. It does not supply either confidentiality or freshness for private mutable state.
    ],
    basis: [Illustrative leakage extension of sealing in [HW], keeping its save and restore rules.],
  ),
  R08: (
    title: "An unordered channel preserves access control but loses FIFO order",
    kind: "Weaker channel contract · messages may arrive out of order",
    body: [
      Keep the capability checks, but replace each queue with a bag, or multiset, of messages. Unlike a set, a bag records repeated occurrences. A permitted send inserts one occurrence; a receive may choose any present occurrence and remove it.
      $ "send"(m): B<-B ⊎ {m}, $
      $ "receive": "choose" m in B, quad B<-B ∖ {m}. $
      The difference symbol here removes one occurrence. An empty or unauthorized receive still returns none. The primitive does not add message loss or fabrication, but it removes the guarantee of arrival in send order.

      #heading(level: 2)[Commuting operations tolerate either arrival order]
      A collector receives two nonnegative contributions, 3 and 5, and adds each received amount to its total. Starting at zero, either order produces
      $ (0+3)+5=(0+5)+3=8. $
      After both messages are processed, the total is 8. Permission checks still prevent unauthorized tasks from inserting messages. Eventual processing is a separate scheduling condition, just as for the FIFO channel.

      #heading(level: 2)[Order-sensitive commands produce different results]
      Now the messages are “set x to 1” and “double x,” sent in that order with x initially 0. FIFO processing gives 2. The bag may return “double” first, producing 0, then “set,” producing 1.

      Both executions meet the weaker channel contract. The application must not infer send order from receive order.

      #heading(level: 2)[Sequence numbers move ordering into the protocol]
      A sender can attach increasing numbers and a receiver can buffer later messages until missing earlier ones arrive. This adds state and a new progress dependency: waiting for a missing number can block processing. It does not restore order automatically just because the channel carries numbers.

      The weaker primitive is sufficient when operations commute or order has no specified meaning. When order changes the result, either retain FIFO or prove the additional ordering protocol.
    ],
    basis: [Illustrative weakening of the FIFO component in [CON], retaining capability checks.],
  ),
  R09: (
    title: "Fire-and-forget tasks cannot return a joined result",
    kind: "Weaker task interface · spawn without join",
    body: [
      Keep task creation and inherited ownership, but remove join and any built-in way for the parent to read the child’s result. A spawn operation starts the child and immediately returns a task identifier; the eventual child result is discarded by this interface.

      #heading(level: 2)[Launch a background log append]
      A parent spawns a child that appends “request 7 received” to a log, then continues handling requests. The parent does not need the child’s return value to choose its next action.

      Once the child is scheduled and its append completes, the log contains the record. This is useful for an explicitly best-effort background task. The parent’s immediate reply means “the task was created,” not “the append has finished.”

      #heading(level: 2)[Parent completion does not establish child completion]
      A permitted trace is
      $ "spawn child", quad "parent returns", quad "child appends later". $
      With an unfair scheduler, the final append may never occur. Even under fair scheduling, there can be an arbitrarily long finite delay unless a stronger bound is assumed.

      In the full primitive, a legitimate parent can wait at join until the child result becomes available. Without join, the task identifier alone does not carry that completion evidence or return value.

      #heading(level: 2)[An acknowledgment channel can rebuild the missing behavior]
      Give parent and child a private channel. After appending, the child sends a message containing a task key and its result; the parent waits for the matching message. This can implement a form of joining, but it needs channel permissions, correlation of replies with children, and delivery/processing assumptions.

      The weaker interface therefore supports independent background work. Code requiring “continue only after the child has finished successfully” must add a completion protocol or retain join. Merely spawning a task does not prove the task’s effect occurred.
    ],
    basis: [Illustrative restriction of [CON] that keeps spawn and ownership but omits result retrieval.],
  ),
  R10: (
    title: "Fixed call scripts cannot branch on lower-level replies",
    kind: "Weaker linking fragment · straight-line expansion only",
    body: [
      Restrict the implementation of each high-level request c to a preselected finite list of lower-level calls. Their arguments depend on c, but not on replies produced while the list runs:
      $ J(c)=c_1 (c); c_2 (c); dots; c_m (c); "return"(()). $
      Each reply is discarded. The lower service state still carries forward between calls. This is a restricted implementation language, not a weaker state-persistence contract.

      #heading(level: 2)[Mirror a public record into two reliable logs]
      Define mirror(m) as “append m to log A; append m to log B; return unit.” Assume each append handler always appends correctly and completes, and the client runs the two calls sequentially.

      From empty logs the states are
      $ ([],[]) -> ([m],[]) -> ([m],[m]). $
      Thus a completed script leaves m in both logs. The intermediate state already shows that the two appends are not one atomic update.

      #heading(level: 2)[A fixed script has a direct fold interpretation]
      For deterministic handlers, evaluate the calls in list order, using each produced state as the next call’s input. Induction on list length proves this final-state calculation. Dovetail already includes this interpretation theorem for request scripts that discard replies.

      The general linking constructor allows more: each $J(c)$ can itself be an adaptive program using continuations, random samples, and reply-dependent choices.

      #heading(level: 2)[Conditional recovery needs the richer language]
      Suppose a lower call returns a fresh handle h, and the next call must use h. A list fixed before execution cannot supply that previously unknown handle. Similarly, it cannot choose “retry only if the previous result was failure” by inspecting that result.

      A lower-level compound operation could hide this logic inside its own handler, but that would move the missing capability into another primitive. Straight-line expansion is sufficient for fixed sequences with known arguments; adaptive implementation requires the original continuation mechanism.

      Neither form of linking alone makes several lower calls atomic under concurrent interleaving. That remains a separate property to specify and prove.
    ],
    basis: [The restricted script constructor and its fold theorem are in [I]. The two-log example is illustrative; general linking is [LANG].],
  ),
)

#let entry(id, title, body, example, sources) = {
  set text(size: 12pt)
  show math.equation: set text(size: 13pt)
  let category = if id.starts-with("P") { "Properties" } else if id.starts-with("A") { "Assumptions" } else { "Primitives" }
  section(category + " / " + id, title, id: id)
  body
  v(10pt)
  line(length: 100%, stroke: 0.6pt + rule)
  v(6pt)
  heading(level: 2, example-titles.at(id))
  example
  v(1fr)
  small([Source: #sources.])
  pagebreak(weak: true)
  let alternative = alternatives.at(id, default: none)
  if alternative != none {
    set text(size: 11pt)
    show math.equation: set text(size: 12.5pt)
    section(id + " / " + alternative.kind, alternative.title, id: id + "-alternative")
    alternative.body
    v(1fr)
    small(alternative.basis)
    pagebreak(weak: true)
  }
}
#let study(kicker, title, id: none, body) = {
  section(kicker, title, id: id)
  body
  pagebreak(weak: true)
}
#let pageof(id) = context counter(page).at(label(id)).first()
#let indexline(id, name) = block(above: 0pt, below: 5pt)[
  #grid(columns: (27pt, 1fr, 15pt), column-gutter: 4pt,
    text(fill: teal, weight: "bold", id), link(label(id), name), align(right, small(pageof(id))))
]

#v(35pt)
#text(size: 10pt, weight: "bold", fill: teal, tracking: 0.8pt)[PROTOCOLS, DEFINITIONS, AND PROOFS]
#v(14pt)
#heading(level: 1, text(size: 36pt)[Dovetail by example])
#text(size: 20pt)[A mathematical guide]
#v(27pt)
#grid(columns: (1fr, 1fr, 1fr), gutter: 12pt,
  box([#text(size: 27pt, weight: "bold")[20]\ Properties]),
  box([#text(size: 27pt, weight: "bold")[10]\ Assumptions]),
  box([#text(size: 27pt, weight: "bold")[10]\ Primitives]))
#v(23pt)
Suppose a payment request succeeds, but its acknowledgment is lost. The client retries. Should another payment occur? How should the protocol remember the first one? What must survive a restart? What exactly would a proof establish?

This guide assumes familiarity with programming and finite-state machines, but no background in protocol theory or Lean. It builds the mathematical model from those starting points. Every entry has a worked example. Each assumption and primitive also has a companion page showing what works with a weaker alternative. Five longer studies develop protocols from requirements and explain their proofs.

*Three terms used throughout.* A *property* is what we want to prove, such as “a retry cannot pay twice.” A *primitive* is an operation we build with, such as an atomic storage update. An *assumption* describes what we rely on, such as the implementation preserving that storage across restarts.

*How to read it.* Pages #pageof("model")–#pageof("notation") build the formalization from state machines. They introduce scheduling, probability, observations, incentives, and the mathematical DSL, with a notation reference at the end. Each of the forty entries can then be read on its own. The protocol studies begin on page #pageof("payment"). Read their requirements before their algorithms: the proof only answers the requirements actually stated.

*About the ordering.* The three lists retain independent descending rankings by general importance to protocol design. Broad correctness requirements come first. This is a reading priority, not a claim that privacy or representation is less important in a system built for those purposes.

The main definitions and protocol studies follow the cited repository sources. New alternative designs have mathematical arguments, not additional Lean certificates. Code and proof syntax are omitted; the source map locates the existing developments.
#pagebreak()

#section("Contents", "Find a property, premise, or protocol")
#small[Start from state machines on page #pageof("model"). The mathematical DSL begins on page #pageof("dsl"). The notation reference is on page #pageof("notation"). Weaker alternatives are explained on page #pageof("comparisons"). Each A/R entry is followed by its comparison.]
#v(9pt)
#grid(columns: (1.12fr, 1fr), column-gutter: 22pt, [
  #heading(level: 2)[Properties to require]
  #set text(size: 9.2pt)
  #indexline("P01", "Safety and invariants")
  #indexline("P02", "Liveness and termination")
  #indexline("P03", "Authentication")
  #indexline("P04", "Agreement")
  #indexline("P05", "Atomic settlement")
  #indexline("P06", "Conservation of resources")
  #indexline("P07", "Replay resistance")
  #indexline("P08", "Confidentiality")
  #indexline("P09", "Byzantine resistance")
  #indexline("P10", "Coalition resistance")
  #indexline("P11", "Incentive compatibility")
  #indexline("P12", "Differential privacy")
  #indexline("P13", "Finality")
  #indexline("P14", "Per-request availability")
  #indexline("P15", "Individual rationality")
  #indexline("P16", "Welfare maximization")
  #indexline("P17", "Representation fairness")
  #indexline("P18", "Accountability")
  #indexline("P19", "Resource and time bounds")
  #indexline("P20", "Behavioral refinement")
], [
  #heading(level: 2)[Premises to justify]
  #set text(size: 9.2pt)
  #indexline("A01", "Operation conformance")
  #indexline("A02", "Correct initialization")
  #indexline("A03", "Authenticated membership")
  #indexline("A04", "Fault threshold")
  #indexline("A05", "Observation boundary")
  #indexline("A06", "Exact private randomness")
  #indexline("A07", "Delivery and processing fairness")
  #indexline("A08", "Code and data integrity")
  #indexline("A09", "Rollback resistance")
  #indexline("A10", "Utility-model fidelity")
  #v(10pt)
  #heading(level: 2)[Operations to build with]
  #indexline("R01", "Typed stateful calls")
  #indexline("R02", "Sampling and sequencing")
  #indexline("R03", "Private-memory processes")
  #indexline("R04", "Explicit scheduling")
  #indexline("R05", "Authenticated provenance")
  #indexline("R06", "Atomic versioned storage")
  #indexline("R07", "Sealed snapshots")
  #indexline("R08", "Capability-controlled channels")
  #indexline("R09", "Task spawning and joining")
  #indexline("R10", "Service linking")
])
#v(12pt)
#heading(level: 2)[Five protocols, from requirements to proofs]
#set text(size: 9.5pt)
#grid(columns: (1fr, auto), row-gutter: 6pt,
  link(<payment>)[Payments with retries: conservation and at-most-once effects], pageof("payment"),
  link(<auction>)[A resource auction: allocation, payments, and truthful bidding], pageof("auction"),
  link(<costsharing>)[Shared infrastructure: resistance to coordinated reporting], pageof("costsharing"),
  link(<survey>)[A private survey: transcript privacy and repeated releases], pageof("survey"),
  link(<broadcast>)[Byzantine broadcast: agreement, validity, and eventual delivery], pageof("broadcast"))
#pagebreak()
#set text(size: 11pt)

#study("Formalization / 1 · start with state machines", "A protocol is a system of interacting machines", id: "model")[
  A protocol tells several programs how to interact: which messages they send, which operations they accept, and how they update their state. We model those rules as state machines, then ask what remains true across their possible executions.

  #heading(level: 2)[States, requests, replies, and transition guards]
  For one deterministic service, write
  $ S quad "state space", quad s_0 in S quad "initial state", $
  $ T:S times C -> S times R. $
  C is the set of requests and R the set of replies. If $T(s,c)=(s',r)$, request c changes state s to s′ and returns r. This is a Mealy-style machine: an input produces an output and a next state. A *guard* is a Boolean condition selecting a transition branch, such as “the account has enough money.”

  In a familiar finite-state machine, S is a finite list of states. Here a state may contain balances, queues, sets, and program counters. Unless these are bounded, S is infinite. We still use the same transition reasoning: start in $s_0$, apply a rule, repeat. Think of an extended state machine with variables.

  #heading(level: 2)[Local machines combine into a global state]
  A client, a server, and a network can be modeled together:
  $ s=(s_"client",s_"server",Q), $
  where Q records pending messages. The client may know it sent a payment but not know whether the server executed it. The mathematical proof can inspect the whole tuple; the client cannot.

  A *participant* is an actor following some program. “Honest” means it follows the specified program. A faulty participant may choose another permitted behavior. Its freedom still has limits: for example, it may send arbitrary requests without having direct write access to the server’s balance field.

  #heading(level: 2)[The allowed transitions determine the claim]
  A payment model that moves two balances in one step assumes an *atomic* operation: no modeled observer sees a state between the debit and credit. To study a crash between them, add intermediate states and a crash transition. To study retries, represent request identities and repeated calls. A proof covers the machine we define, including its explicit fault actions.
]

#study("Formalization / 2 · a first complete transition", "Model a payment and its repeated request", id: "payment-model")[
  For two fixed accounts, choose
  $ s=(b_p,b_q,H), quad b_p,b_q in NN, quad H subset.eq NN. $
  $NN={0,1,2,dots}$ is the set of natural numbers. $b_p$ is the payer’s balance, $b_q$ the payee’s, and H the finite set of successful request keys. A key names an operation: retrying key 7 means “try the same operation again.”

  #heading(level: 2)[Reject used keys and unaffordable amounts]
  A request supplies key k and nonnegative amount a. Its next-state rule is
  $ T_(k,a) (b_p,b_q,H)=cases(
    (b_p-a,b_q+a,H union {k}) & quad "if" k in.not H and a<=b_p,
    (b_p,b_q,H) & quad "otherwise".
  ) $
  The symbols $k in.not H$ and $H union {k}$ mean “k is absent” and “insert k.” A successful branch also returns true; a rejected branch returns false. This display omits that reply so we can focus on the state. Recording the key and moving the balances form one atomic transition.

  #table(columns: (1fr, 1fr, 1fr), inset: 8pt, stroke: 0.4pt + rule,
    [Request], [State before], [State after],
    [Pay 3 using key 7], [$(10,0,emptyset)$], [$(7,3,{7})$],
    [Retry the same request], [$(7,3,{7})$], [$(7,3,{7})$],
    [Pay 8 using key 8], [$(7,3,{7})$], [$(7,3,{7})$])

  #heading(level: 2)[A trace records states; a history also records events]
  A *trace* $rho:NN->S$ maps each step number to the state after that many steps. In the table,
  $ rho(0)=(10,0,emptyset), quad rho(1)=rho(2)=rho(3)=(7,3,{7}). $
  A *history* can also record the requests, replies, and emitted events. The final state alone does not say whether a retry occurred. An *event* is a recorded occurrence, such as “key 7 transferred 3” or “key 7 was rejected.” To prove that an external effect occurs at most once, represent that effect in the state or events.

  This small model already supports two different proofs: the balances always sum to 10, and a successful key can never cause a second transfer. Neither proof says that the network will deliver a reply.
]

#study("Formalization / 3 · concurrency and progress", "A scheduler chooses which machine steps next", id: "scheduling")[
  In an asynchronous system, there is no assumed common clock or fixed message delay. We describe one global step at a time. An action may run a local computation, deliver one pending message, cause a fault, or do nothing.
  $ rho(0)=s_0, quad rho(t+1)=T(rho(t),a_t). $
  Here $a_t$ is the action selected at step t. A *schedule* is the sequence $a_0,a_1,dots$. A *scheduler* is a rule choosing that sequence, possibly in response to the history so far. The step index t counts transitions; it is not measured in seconds.

  #heading(level: 2)[Sending, receiving, and processing are separate steps]
  #table(columns: (1fr, 1.8fr), inset: 8pt, stroke: 0.4pt + rule,
    [Scheduled action], [Resulting change],
    [Send request 7], [Add a message to the network queue.],
    [Idle], [Leave the modeled state unchanged.],
    [Deliver request 7], [Move the message into the server’s inbox.],
    [Process request 7], [Run the payment guard and update the ledger.])
  A step that leaves the state unchanged is a *stutter*. An action is *enabled* when its guard allows it to perform the specified work. Delivery is enabled when a suitable message is pending; processing may become enabled only after delivery.

  #heading(level: 2)[Fairness excludes indefinite postponement]
  Without a scheduling restriction, the scheduler can choose idle forever. A common restriction is *weak fairness*: if a task remains enabled continuously, it eventually runs. Formally,
  $ forall a,t, (forall u>=t, "enabled"(rho(u),a)) => $
  $ exists u>=t, a_u=a. $
  Read the outer quantifiers as “for each relevant task a and starting time t.” The premise says a stays enabled from t onward. The conclusion says the schedule eventually selects it.

  For a message that remains pending, fairness excludes an infinite wait. It permits any finite wait: 3 steps, 100 steps, or more. A deadline needs a stronger assumption. Network-delivery fairness and local-processing fairness are separate: arriving in an inbox does not force the receiver to act.

  Safety proofs often allow every schedule. Progress proofs restrict schedules explicitly. An *adversarial scheduler* is one allowed to choose inconvenient orders or delays; its access to secret information must also be specified for privacy claims.
]

#study("Formalization / 4 · random transitions", "A randomized step returns a distribution", id: "probability")[
  A deterministic transition chooses one next state. A randomized transition assigns probabilities to possible next states. Write $cal(D)(X)$ for the discrete probability distributions on a set X. A distribution p obeys $p(x)>=0$ and $sum_x p(x)=1$.

  The *support*, $"supp"(p)={x:p(x)>0}$, lists outcomes with positive probability. The *point mass* $delta_x$ puts probability 1 on x. A *probability law* means a distribution. A *kernel* is a function returning a distribution, such as $K(s,a)$ for a state s and action a.

  #heading(level: 2)[Compute noisy answers from their random seeds]
  Let b be a secret bit. Choose a uniform seed from ${0,1,2,3}$: each seed has probability $1/4$. Seed 0 flips b; the other seeds return b.
  #table(columns: (1fr, 1fr, 1fr), inset: 8pt, stroke: 0.4pt + rule,
    [Secret b], [Output 0], [Output 1],
    [0], [$3/4$], [$1/4$],
    [1], [$1/4$], [$3/4$])
  Let L(b) be the output distribution. A probability *event* B is a set of outcomes, such as ${1}$. Then $L(0)[B]=1/4$. This use of “event” means a set whose probability we ask about; a recorded protocol event is an individual occurrence in a history.

  #heading(level: 2)[Projection keeps only the observed part]
  If a run returns state/reply pair $(s,r)$ but the observer sees only r, apply $f(s,r)=r$. The *pushforward* $f_*p$ is the distribution of f(x) when x is drawn from p. This sums probabilities of outcomes with the same visible result. A *marginal* is the special case of keeping one component of a tuple.

  #heading(level: 2)[Sequencing multiplies and sums branch probabilities]
  In $p >>= k$, draw x from p, then draw y from k(x):
  $ (p >>= k)(y)=sum_x p(x) k(x)(y). $
  This operation is called *bind*. If a fair coin chooses a payment of 2 or 4, final balances from $(10,0)$ have distribution
  $ 1/2 dot delta_((8,2)) + 1/2 dot delta_((6,4)). $
  The expected payee balance is 3, the probability-weighted average. No execution ends with payee balance 3. An expectation is a summary of outcomes, not an additional outcome.
]

#study("Formalization / 5 · information and attackers", "Participants act on their views and memory", id: "views")[
  The global state is visible to the mathematical proof. Each participant receives only a *view*: the information its interface exposes. A *transcript* is the sequence of observed messages, replies, or events. For history h, $o_i (h)$ is participant i’s view of that history.

  In a sealed auction, the global state may contain every bid. Before settlement, bidder A’s view can contain only A’s bid and its acknowledgment. *Sealed* means other bids remain hidden during this phase. At settlement, the service chooses the allocation and applies payments; the published winner and price then become allowed disclosures.

  #heading(level: 2)[A controller is the participant’s choice rule]
  A *controller*, or strategy, chooses actions from the information available to it. With retained private memory, its type is
  $ k_i : Theta_i times O_i times M_i -> cal(D)(A_i times M_i). $
  Here $Theta_i$ is the set of private inputs, $O_i$ the views, $M_i$ the memory states, and $A_i$ the actions. The product sign $times$ forms tuples. The controller receives an input/view/memory tuple and returns a distribution on action/new-memory pairs. An activation means one occasion when this controller runs.

  An honest controller follows the recommended program. A *deviation* replaces its choice rule with another permitted rule. An attacker may submit a false value, retry, or wait. The service still decides whether to accept the request. To forbid duplicate submissions by any caller, enforce a write-once slot in the service; an honest client’s promise to submit only once is insufficient.

  #heading(level: 2)[Coalitions share information and coordinate actions]
  A *coalition* is a set of participants allowed to coordinate. It may pool their views and memory and use a shared random bit: both bid low on 0, both bid high on 1. This gives only the pairs $("low","low")$ and $("high","high")$. Independent bits would also give mixed pairs.

  The *environment* represents outside behavior, such as network scheduling. Dovetail calls the complete interaction machine an *arena*. With participant set N, an arena transition can be written
  $ K:S times A_E times product_(i in N)A_i -> cal(D)(S times E^*). $
  $A_E$ holds environment actions; the product contains one action per participant; $E^*$ is a finite list of emitted events. Controllers choose requests. K determines their effects. A privacy theorem must constrain both participant and environment observations.
]

#study("Formalization / 6 · values and incentives", "A mechanism assigns outcomes and payments", id: "economics")[
  A *mechanism* is a protocol viewed as a rule for allocating resources, selecting collective decisions, or charging payments. To ask whether users benefit from following it, add a model of their preferences.

  #heading(level: 2)[Separate true preferences from submitted reports]
  A participant’s *type* $theta_i$ is its private information, such as the value of receiving a service. For an auction, a valuation $v_i (a)$ is the value participant i assigns to allocation a. Its report $b_i$ is what it tells the service; it need not equal $v_i$.

  A *profile* is one entry per participant: $b=(b_1,dots,b_n)$. The notation $b_(-i)$ means everyone’s reports except i’s. A *direct mechanism* asks users to report their types and computes $M(b)$. A general strategy can also decide when to act, which requests to send, and how to react to replies.

  #heading(level: 2)[Utility converts an outcome into a payoff]
  In the value-minus-payment model, i receives allocation a, pays $p_i$, and gets
  $ u_i=v_i (a)-p_i. $
  This *quasilinear utility* assumes values and money are in comparable units and subtracts money linearly. A user valuing service at 9 and paying 6 gets utility 3. If unserved, it may get utility 0. That zero is a modeling choice, not a universal fact about nonparticipants.

  The *outside option* is the payoff from declining participation. *Individual rationality* means the recommended participation gives at least that payoff. For a random outcome X, *expected utility* is $sum_x Pr[X=x]u_i (x)$. An additional fee, delay cost, or benefit from someone else being served changes the utility equation.

  #heading(level: 2)[Truthfulness compares runs with different reports]
  A second-price auction gives an item to a highest bidder and charges the highest other bid. If the other bids top out at 6 and i values the item at 9, any winning report gives utility 3; a losing report gives 0. Truthful reporting therefore cannot be improved by i changing its report alone.

  A *dominant strategy* has that property for every choice of others’ reports. A *Nash equilibrium* asks the narrower question with the others fixed to their recommended strategies. A coalition comparison lets several users change together; it must say whether they may compensate each other with *side payments*.

  *Escrow* is money reserved before settlement so charges can be collected. A *binding report* is one the user cannot revise after admission. The operational protocol must enforce these rules before report-level incentive mathematics describes its executions.
]

#study("Formalization / 7 · reading requirements", "Quantifiers say which executions a proof covers", id: "requirements")[
  A *predicate* is a true/false condition. $I(s)$ can mean “the balances in state s sum to 10.” A property adds quantifiers specifying where that condition must hold. $forall$ means “for every,” $exists$ means “there exists,” and $=>$ means “implies.”

  #heading(level: 2)[Safety checks every state on every allowed trace]
  For the set $cal(R)$ of allowed traces, the invariant requirement is
  $ forall rho in cal(R), forall t in NN, I(rho(t)). $
  Choose any allowed trace and any step: I must hold. An *invariant* is a predicate preserved throughout execution. Prove it initially, then prove each allowed transition preserves it. Induction covers any number of steps, including retries and adversarially chosen requests.

  *Liveness* instead says $forall rho in cal(R), exists t, Q(rho(t))$: each run eventually reaches goal Q. The witness time may depend on the run. Swapping the quantifiers to $exists t, forall rho$ demands one time witnessing Q for all runs and can be much stronger. A terminal state can repeat forever when we represent finite runs as infinite traces.

  #heading(level: 2)[Privacy compares what two executions reveal]
  Let $x∼y$ mean that inputs x and y agree on everything intentionally public. For observation distributions L(x), perfect confidentiality is
  $ forall x,y, x∼y => L(x)=L(y). $
  For example, two different secret message bits yield the same uniform ciphertext distribution under a fresh one-time-pad key. A *distinguisher* is any test the observer applies to its information. Equal distributions give every such test the same probability in the two cases.

  #heading(level: 2)[Incentives compare payoffs from two strategies]
  Fix true value $v_i$ and others’ reports $b_(-i)$. Dominant truthfulness requires, for every alternative report $b'_i$,
  $ u_i (v_i,M(v_i,b_(-i))) >= u_i (v_i,M(b'_i,b_(-i))). $
  Both sides use the same true preference $v_i$. Only the submitted report changes. Replacing true value by the lie in the utility function would ask the wrong question.

  #heading(level: 2)[One example explains; one counterexample refutes]
  An example checks a selected case. A counterexample is one allowed case violating the formula. A proof must cover all quantified cases. For random systems, “every possible supported path” is stronger than “with probability one”: an individual infinite path can have probability zero even when each of its finite steps is possible.
]

#study("Formalization / 8 · the mathematical DSL", "Service calls form an adaptive program tree", id: "dsl")[
  A *domain-specific language* (DSL) provides a small set of constructors for writing protocol programs. Here the basic client constructors are return, call, and sample. Their meaning is given by equations on states and distributions, rather than by Lean syntax.

  #heading(level: 2)[Each request has an appropriate reply type]
  An interface has request set C and a reply set R(c) for each request c. A payment can return a Boolean; a balance query can return a pair of numbers. A service provides an initial state distribution $mu_0$ and a handler
  $ K_c:S -> cal(D)(S times R(c)). $
  For input state s, $K_c (s)$ gives the next-state/reply distribution. A deterministic handler is the special case that returns a point mass. The service owns S; the client receives replies and cannot read arbitrary fields of S.

  #heading(level: 2)[A continuation chooses what happens after a reply]
  In $"call"(c,k)$, k maps each possible reply to the next program. This function is called a *continuation*. The notation $lambda r.P$ means “a function taking r and producing program P.” For a client returning an optional balance pair, define
  $ k(r)=cases(
    "call"("balances",lambda b. "return"("some"(b))) & "if" r="true",
    "return"("none") & "if" r="false"
  ). $
  Then $P="call"("pay"(7,3),k)$ reads balances after success and returns no balance result after rejection. Both branches have the same result type.
  A program is an interaction tree: a call branches over replies, a sample branches over random choices, and return ends a branch. *Adaptive* means later choices may depend on earlier replies. These terminating client trees are distinct from continuing processes that the scheduler activates repeatedly.

  #heading(level: 2)[Interpretation assigns a distribution to the program]
  The brackets $⟦P⟧_s$ mean “execute program P from service state s.” The result is a distribution over final state/result pairs:
  $ ⟦"return"(x)⟧_s=delta_((s,x)), $
  $ ⟦"call"(c,k)⟧_s=K_c (s) >>= ((s',r) mapsto ⟦k(r)⟧_(s')). $
  The arrow $mapsto$ defines a function from its left-hand input to its right-hand expression. The call equation says: run the handler, receive state s′ and reply r, then run the reply-selected continuation from s′. State is carried forward, not reinitialized.

  Sampling follows the same pattern: draw a value and run its continuation. The payment study uses these constructors for “pay; retry; read balances” and proves an invariant for arbitrary client trees by handling each constructor.
]

#study("Formalization / 9 · premises and building blocks", "Assumptions connect a model to its platform", id: "contracts")[
  A domain assumption is a predicate about a platform or environment. It is a premise of a conditional theorem. A *raw platform* supplies operations without already containing a proof of the desired guarantee.

  #heading(level: 2)[Conformance means performing the specified steps]
  If platform p has handler $H_p$, exact operation conformance is
  $ forall c,s, H_p (c,s)=H_"spec" (c,s). $
  The two handlers must return the same next state and reply for every request c and state s. When implementation and model use different state representations, a *refinement* proof relates them through a projection that drops implementation details.

  A theorem then has the form
  $ forall p, A_1 (p) and dots and A_k (p) => G(p). $
  Read this as: every platform satisfying these k assumptions has guarantee G. For payments, correct initialization and conforming steps imply conservation. Assuming that a platform conserves money would instead largely assume the intended conclusion.

  #heading(level: 2)[Packages name a conjunction of explicit premises]
  For a set J of premise names, define
  $ A_J (p)=and.big_(j in J) A_j (p). $
  The large conjunction means that every listed premise must hold. The untampered-hardware package groups code integrity, data integrity, and no rollback. It does not include secrecy: unchanged data could still be printed publicly.

  An assurance record includes a mathematical subject satisfying the premise inventory, showing the premises can hold together. Allow/ban policies govern registered domain premises. A *logical axiom* is a foundational fact the proof checker accepts without proof; auditing those axioms is a separate check. Allowing a domain premise does not establish it for a physical device.

  #heading(level: 2)[Primitives specify useful operations and attack powers]
  A primitive is a building block with defined behavior. *Substrate* means the services or resources on which a protocol runs. An *ideal* primitive has exactly its mathematical behavior; it is not automatically a verified physical implementation. A *realization* justifies how an implementation provides that behavior.

  Primitives can include both normal calls and adversarial *interference*: for example, authorized storage updates and attacker-chosen restores. They also declare *leakage*, information revealed outward, and work counters. A sealed snapshot may allow restoring an old authentic value. A durable versioned register can prohibit that same action. The choice changes what can be proved.
]

#study("Formalization / 10 · notation reference", "Read the symbols as statements about executions", id: "notation")[
  Symbols are local to each definition. S may name a state space on one page and a served participant set on another; the accompanying text fixes its meaning. A prime, as in s′, names another value, usually the next state. It does not mean a derivative here.

  #heading(level: 2)[Sets, functions, and logical statements]
  #table(columns: (1.05fr, 2fr), inset: 7pt, stroke: 0.4pt + rule,
    [Notation], [Read it as],
    [$x in X$; $X subset.eq Y$], [x belongs to X; X is a subset of Y.],
    [$emptyset$; $|X|$], [Empty set; number of elements of a finite set.],
    [$X union Y$; $X inter Y$; $X ∖ Y$], [Union; intersection; remove Y’s elements from X.],
    [$f:X->Y$; $x mapsto f(x)$], [A function from X to Y; its input-to-output rule.],
    [$X times Y$; $product_i X_i$], [Pairs; tuples with one component for each i.],
    [$forall$; $exists$; $=>$; $<=>$], [For all; there exists; implies; if and only if.],
    [$and$; $or$; $not$], [And; or; not.],
    [$"some"(x)$; $"none"$], [An optional result containing x; no result.])

  #heading(level: 2)[Distributions, programs, and optimization]
  #table(columns: (1.05fr, 2fr), inset: 7pt, stroke: 0.4pt + rule,
    [Notation], [Read it as],
    [$cal(D)(X)$; $x ∼ p$], [Distributions on X; x is drawn from p.],
    [$p[B]$; $"supp"(p)$], [Probability of event B; positive-probability outcomes.],
    [$delta_x$; $f_*p$], [Always return x; distribution after applying f.],
    [$p >>= k$], [Draw x from p, then draw from k(x).],
    [$⟦P⟧_s$; $"Run"(P)$], [Program’s outcome law from s; from the initial law.],
    [$sum_(i in N) z_i$; $max_a f(a)$], [Add one term per i; largest attained function value.],
    [$arg max_a f(a)$], [The set of inputs attaining that largest value.],
    [$QQ$; $RR$; $epsilon$; $delta$], [Rationals; reals; named error or privacy parameters.])

  In privacy, $x∼y$ can instead mean the explicitly defined relation “same public information.” In differential privacy, $x approx y$ means *adjacent inputs*: the particular protected change, such as replacing one database record. The surrounding definition distinguishes these uses from random sampling.
]


#entry("P01", "Safety: preserve the state invariant", [
State invariance excludes forbidden states from every permitted execution. It is one form of safety: generally, every safety violation has a finite prefix whose every infinite extension also violates the property. Balance validity and authorization are common state-invariant examples.
$ forall rho in cal(R), forall t in NN, I(rho(t)). $
Here $cal(R)$ is the set of allowed state traces, t a step number, and I a true/false condition on states, such as “no balance is negative.” A standard proof establishes I initially and preserves it under every supported transition:
$ I(s) and s' in "supp"(K(s,a)) => I(s'). $
Here K gives the distribution of next states, omitting any reply or event component. Its support contains states of positive probability; a ranges over all permitted actions. A support-compatible path is one whose every step has positive probability under its chosen action. Dovetail lifts the step argument to all such paths. A probabilistic alternative is $mu[{rho : exists t, not I(rho(t))}] <= beta$. Here μ is a probability distribution on whole paths and β the allowed failure probability. Small failure probabilities at individual times alone do not bound failure ever.

Invariants are proved in the auction, treasury, broadcast, and storage examples. A safety proof permits the protocol to remain idle forever.
], [
Start with payer/payee balances $(10,0)$ and let I mean “both balances are nonnegative and their sum is 10.” A payment of 3 produces $(7,3)$, so I still holds. A request to pay 8 from the remaining 7 is rejected, leaving $(7,3)$.

The proof considers those same two branches for arbitrary balances and amounts. Rejection preserves I because nothing changes. A successful payment preserves it because
$ (b_p-a)+(b_q+a)=b_p+b_q, quad a<=b_p. $
The inequality also keeps $b_p-a$ nonnegative. Induction extends the argument to any sequence of requests. By contrast, a handler that debits 3 but credits 4 produces $(7,4)$: its total is 11, giving a concrete counterexample.
], "[T], [I], [C]; infinite-event bounds: [E]")


#entry("P02", "Liveness: eventually reach the goal", [
Liveness requires a desired event eventually to occur. Let $cal(R)$ be the allowed traces and Q a true/false condition expressing the goal:
$ forall rho in cal(R), exists t in NN, Q(rho(t)). $
Taking Q to mean “the operation has finished” gives eventual completion. Irreversible completion additionally requires persistence from every occurrence; a later stable suffix cannot excuse an earlier revocation. Taking Q to mean “every honest recipient delivered the source value” gives a broadcast progress obligation. Scheduling and network assumptions restrict $cal(R)$ explicitly.

Almost-sure termination instead says
$ mu[{rho : exists t, Q(rho(t))}] = 1. $
Here μ is the probability law on entire runs. Probability one, called almost sure, allows exceptional infinite paths of probability zero. Requiring success on every path whose steps are possible is stronger. A deadline or expected-time bound requires an additional quantitative claim.

Reliable broadcast proves eventual validity and propagation under its fault and fairness hypotheses. Fair scheduling is about taking enabled steps; the proof must still show that those steps make progress.
], [
A process holds a counter initially equal to 3. Its only useful action decrements a positive counter; done means the counter is 0. A progressing execution can look like
$ 3,3,2,2,2,1,0,0,dots. $
The repeated states are idle scheduler steps. If decrement remains enabled while the counter is positive and the scheduler is weakly fair, a decrement must eventually occur. Repeating that argument three times reaches 0.

Without fairness, $3,3,3,dots$ is an allowed execution and termination is false. Fairness still allows an arbitrarily long finite wait before the first decrement. Thus there are at most three successful decrements, but no fixed bound on elapsed scheduler steps.
], "[T], [B], [AS]; probability interpretation: [E]")


#entry("P03", "Authentication: connect acceptance to an origin", [
Authentication connects an accepted event to a genuine earlier action by the claimed peer. Let e be an event sequence and k a tuple recording sender, receiver, roles, session, and message contents. A session identifies one run of an operation. This matching key is not a cryptographic secret key.
$ forall k,t, "commit"(k,e_t) => exists u<t, "running"(k,e_u). $
Here commit means an acceptance event; running means a genuine matching action by the claimed sender. *Injective* means one-to-one: for each key, a witness function $w:NN->NN$ must assign a different earlier action to each acceptance:
$ w(t)=w(t') => t=t' quad "for commits with key" k. $
Here w also satisfies the earlier-event condition above. Ordinary authentication allows several acceptances to match one genuine send.

Dovetail defines both versions. Reliable broadcast proves no fabrication under its authenticated transition model. Its receiver-local authentication is not automatically transferable signature evidence. Signatures alone also permit replay; session binding and duplicate handling remain separate obligations.
], [
Suppose event 2 records Alice authorizing “pay Bob 3 under request 7,” and event 5 records Bob accepting exactly that authorization. Set
$ k=("Alice","Bob","payer","payee",7,3). $
The witness for the acceptance is $u=2<5$. An acceptance for amount 4 has a different key and no matching witness, so authentication fails for that event.

Now add a second acceptance at event 6 for the original key. Ordinary authentication still holds: both acceptances can point to event 2. Injective authentication fails if event 2 is the only matching authorization, because the two commits need distinct witnesses. This is why “the message came from Alice” does not itself establish “this is a new authorized operation.”
], "[T], [B], [PR]")


#entry("P04", "Agreement: honest decisions cannot conflict", [
Honest parties that decide must decide the same value, including at different times. Let $d(s,i)$ be participant i’s optional decision and H the honest set.
$ forall t,u, forall i,j in H, forall x,y, $
$ d(rho(t),i)="some"(x) and d(rho(u),j)="some"(y) => x=y. $
The two time variables matter: a same-time condition can miss a protocol that switches everyone’s decision together. If there are multiple consensus instances, include an instance identifier and compare decisions only within that instance.

Cross-time agreement is proved for reliable broadcast under authenticated persistent transitions and the specified Byzantine threshold. Network fairness and an honest source are unnecessary for that safety result. A quorum is a set of participants whose endorsements meet a threshold. Intersecting quorums support agreement when they share an honest signer that cannot approve conflicting values for this instance.

Agreement does not imply decision, input validity, or censorship resistance. Those are additional requirements with additional premises.
], [
Three honest replicas start undecided. Their decisions evolve as follows; a dash means no decision.
#table(columns: (auto, 1fr, 1fr, 1fr), inset: 6pt, stroke: 0.4pt + rule,
  [Time], [A], [B], [C],
  [0], [—], [—], [—],
  [1], [7], [—], [—],
  [2], [7], [7], [—],
  [3], [7], [7], [7])
Every pair of decisions is 7, so agreement holds. If C decides 8 at time 3, A’s decision at time 1 and C’s at time 3 violate the formula. The all-undecided trace also satisfies agreement: there are no two conflicting decisions. A separate liveness requirement rules out that useless behavior.
], "[T], [B], [Q]")


#entry("P05", "Atomic settlement: apply all effects or none", [
Settlement applies the outcome, such as moving money and delivering an asset. Atomic settlement must not leave only some participants with completed effects. For transaction x, let $N_x$ be its participants, $E_i (s,x)$ its effect on i, and $C_x (s), A_x (s)$ its Boolean commit and abort flags: the transaction decided to proceed or to cancel, respectively. At every time:
$ (forall i in N_x, E_i (rho(t),x)) or (forall i in N_x, not E_i (rho(t),x)), $
$ E_i (rho(t),x) <=> C_x (rho(t)) quad (i in N_x), $
$ A_x (rho(t)) => not C_x (rho(t)) and forall i in N_x, not E_i (rho(t),x). $
These are the all-or-none and decision/effect clauses of Dovetail’s atomicity predicate. They concern committed effects; protocols with provisional states must represent those separately.

The transaction examples distinguish atomic outcomes from blocking and timeouts. Atomicity alone does not force a decision or prevent a later reversal. Transaction resolution is a response obligation; finality requires persistence. A single atomic model step is a substrate choice, not a proof about a distributed database implementation.
], [
Alice exchanges an asset for Bob’s payment. Record two committed-effect bits: $E_A$ means Alice received the money; $E_B$ means Bob received the asset. Before settlement they are $(0,0)$, with neither commit nor abort set.

A successful atomic step sets
$ (E_A,E_B,C,A):(0,0,0,0) -> (1,1,1,0). $
An abort instead gives $(0,0,0,1)$. Both outcomes meet the displayed definition. A split implementation that first reaches $(1,0,0,0)$ violates it: Alice has a committed effect without Bob’s effect or a commit decision.

An implementation may record tentative reservations separately. Calling a reservation “committed” changes which intermediate states the atomicity predicate permits.
], "[T]; examples: [TX]")


#entry("P06", "Conservation: account for every unit of value", [
Conservation makes creation, destruction, and movement of money or other resources explicit. In a closed ledger with balances $b_i$, escrow e, and operator balance r:
$ forall t, sum_(i in N) b_i (rho(t)) + e(rho(t)) + r(rho(t)) = B_0. $
$B_0$ is the initial total. For an open ledger, recorded external inflows and outflows must appear in this equation. All balances and accounting categories must have declared units and nonnegativity conditions where needed.

The budgeting treasury proves $"cash"(s)+sum_p "credit"_p (s)=B$ for every supported final state of an arbitrary adaptive terminating client. Auction models separately prove their ledger equations.

Conservation differs from economic budget balance: a mechanism can conserve ledger money while retaining positive operator revenue. No deficit means receipts cover expenditures. Zero net transfers, budget feasibility, and conservation are distinct predicates and should not be substituted for one another.
], [
A treasury starts with cash 10 and two project credits $(0,0)$. Paying 3 to the first project gives
$ ("cash",c_1,c_2)=(7,3,0), quad 7+3+0=10. $
Paying 2 to the second gives $(5,3,2)$, again totaling 10. Rejecting a retry of either payment preserves that total.

If a handler increases the first credit to 4 after debiting only 3, the result $(7,4,0)$ totals 11 and violates conservation. If it instead correctly transfers 3 to an operator account, conservation can still hold—but only if that operator account is included in the sum. The list of accounts determines what the equation actually measures.
], "[PB], [PBA], [VCG]; auction: [AU]")


#entry("P07", "Replay resistance: one effect per request key", [
Repeating a request should not repeat the protected effect. For an effect predicate indexed by a replay key k:
$ forall k,t,u, "effect"(k,e_t) and "effect"(k,e_u) => t=u. $
This is at-most-once effect execution. Receipt acknowledgments and duplicate rejections may happen many times. The key must identify the intended operation and its security scope; a global integer with no session or payer binding may be inadequate.

A related state property is idempotence, $f(f(s))=f(s)$. It is useful but not identical: final-state equality can hide repeated external effects. Those effects must be represented as events or ledger changes.

The atomic store rejects a second claim using the old version. The public-budget treasury rejects payments already present in its durable paid set. A failed or lost acknowledgment does not establish exactly-once completion: eventual delivery is separate. If a restart forgets the paid set, the same reasoning no longer applies.
], [
Request 7 transfers 3 units at event 4. Its acknowledgment is lost, so the client repeats request 7 at event 9. The service finds 7 in its durable paid set and emits a rejection, not another transfer effect.

The event set for this key is therefore ${4}$, satisfying the at-most-once condition. If the retry also transfers money, it becomes ${4,9}$ and the equation $4=9$ required by replay resistance is false.

A new request 8 may transfer another 3: equal payloads need not mean equal operations. Conversely, reusing key 7 with amount 4 must still be rejected under this particular key policy. The service cannot deduce the client’s intention from the amount alone.
], "[T], [ST], [PB], [PBA]")


#entry("P08", "Confidentiality: hide the protected input", [
Confidentiality says that changing protected information does not change what the specified observer can learn. Let $x ∼ y$ mean that the two inputs agree on information intentionally made public, and let L(x) be the distribution of everything the observer sees.
$ forall x,y, x ∼ y => L(x)=L(y). $
This is perfect privacy. A statistical relaxation requires, for every event B,
$ L(x)[B] <= L(y)[B]+delta, quad L(y)[B] <= L(x)[B]+delta. $
The observer may include a coalition’s pooled views and retained memory. In an interactive theorem, the comparison must quantify over the allowed attacks, environments, and observation horizons, using the same attack in both worlds.

Sealed-auction privacy compares pre-release observations. After winner or price publication, the relation must permit that disclosure. A computational variant bounds the probability difference achievable by tests with limited computation. “Negligible” means decreasing faster than every inverse polynomial in a security parameter. This needs an explicit model of allowed computation. Hiding a state field in the mathematical notation is not itself an execution privacy proof.
], [
For a one-bit one-time pad, choose a uniform secret key k and reveal only $c=m xor k$.
#table(columns: (1fr, 1fr, 1fr), inset: 6pt, stroke: 0.4pt + rule,
  [Message], [Probability c = 0], [Probability c = 1],
  [0], [$1/2$], [$1/2$],
  [1], [$1/2$], [$1/2$])
The two ciphertext laws are equal. With no message information designated public, this proves perfect privacy for that observation.

If the observer receives $(c,k)$, consider event $B={(0,0),(1,1)}$. It has probability 1 when $m=0$ and 0 when $m=1$. The enlarged observation is not private: the observer can recover $m=c xor k$. Privacy is a statement about both the operation and the observation.
], "[PV], [AU], [C]; one-time-pad example: Dovetail/Examples/OneTimePad.lean")


#entry("P09", "Byzantine resistance: tolerate malicious actors", [
A Byzantine participant may behave arbitrarily within its interface: lie, send conflicting messages, or stop. It need not try to maximize a payoff. Given a fault set F, let $cal(R)(F)$ include all allowed attacks and schedules, and let $Q_F$ be the guarantee for the remaining honest parties.
$ forall F subset.eq N, |F|<=f => forall rho in cal(R)(F), Q_F (rho). $
Q may combine agreement, validity, and conditional progress. The content lies both in Q and in the execution family: proving this for a family containing only one scripted attack proves very little.

The broadcast development quantifies over asynchronous action sequences under a static fault threshold. Other controller interfaces allow pooled observations, correlated actions, and arbitrary retained memory. A static fault set stays fixed throughout a run. Adaptive corruption would let the attacker choose new compromised identities as the run unfolds; it needs an extended model.

This property differs from equilibrium: a protocol can deter profitable deviations while still being vulnerable to a participant willing to lose money to disrupt it. Liveness premises need not force faulty participants to cooperate.
], [
Take four replicas A, B, C, D, with D faulty. D can send “red” to A, “blue” to B, remain silent toward C, or replay old messages. Byzantine agreement must survive every such permitted combination, not merely a test where D stays silent.

In the broadcast protocol later in this guide, an honest participant accepts a final value only after three distinct READY senders. READY is a protocol message tag for the readiness phase. At least two are honest because only one identity is faulty. The safety proof establishes that all honest READY messages for the instance carry one value. Therefore every honest delivery has that value.

The hypothesis is essential. With two faulty replicas, a set of three senders may have only one honest member; the stated one-fault theorem no longer applies.
], "[T], [B], [C], [PROC]")


#entry("P10", "Coalition resistance: prevent coordinated gains", [
Fix everyone’s actual private values (their true type profile), recommended-play payoffs $U_i$, and a nonempty cooperating group C. Let $U_i^d$ be expected payoffs under a permitted joint deviation d, with outsiders unchanged. A Pareto gain leaves every member at least as well off and makes one strictly better off. No Pareto gain requires, for every C and d:
$ not ((forall i in C, U_i^d >= U_i) and (exists i in C, U_i^d > U_i)). $
The weaker no-all-strict-gain condition only forbids every member improving strictly. If members can transfer payoff to each other, the sum is relevant; transferable-utility resistance requires
$ sum_(i in C) U_i^d <= sum_(i in C) U_i. $
This sum comparison matters when a winner can compensate a losing accomplice. The stronger per-member condition $forall i in C, U_i^d<=U_i$ implies both no Pareto gain and the displayed sum bound.

Shared infrastructure proves no Pareto gain for arbitrary coalitions and correlated randomization at fixed true values, under its utility model. Its transferable guarantee has a narrower coalition domain. The repository contains side-transfer counterexamples. Expectations over private-type uncertainty are a separate question from randomizing an attack at fixed types.
], [
Consider a second-price auction with true values $(3,2,1,0)$. Truthful reports make bidder A win and pay 2, giving utilities $U_A=1$ and $U_B=0$.

A and B coordinate: A still reports 3, but B reports 0. The next-highest report becomes 1, so A pays 1. Now
$ (U'_A,U'_B)=(2,0), quad (U_A,U_B)=(1,0). $
B is unharmed and A strictly gains. This violates no-Pareto-gain coalition resistance, even though the auction is individually strategyproof. It is not an all-members-strict-gain witness, because B’s utility stays equal.

The shared-infrastructure study proves the stronger no-Pareto-gain requirement for a different rule. The example above explains why unilateral truthfulness is insufficient.
], "[G], [CS], [CSA]; auction counterexample: Dovetail/Examples/Vickrey.lean")


#entry("P11", "Incentives: make the recommended strategy best", [
A recommended strategy is incentive compatible when permitted unilateral deviations do not improve payoff. A direct mechanism M maps submitted private-value reports to outcomes. Let $theta_i$ be i’s true value, $b_(-i)$ others’ reports, and $b'_i$ an alternative report. Dominant-strategy truthfulness means
$ forall i,theta_i,b_(-i),b'_i, $
$ u_i (theta_i,M(theta_i,b_(-i))) >= u_i (theta_i,M(b'_i,b_(-i))). $
The inequality holds for every report profile of the other participants. By contrast, Nash equilibrium fixes their recommended strategies. Its approximate form is
$ epsilon>=0, quad forall i,tau_i, U_i (sigma[i <- tau_i]) <= U_i (sigma)+epsilon. $
Here σ is the recommended strategy profile, $sigma[i <- tau_i]$ replaces only i’s strategy, and ε is the allowed payoff improvement. Utility and available deviations must be stated. For randomized executions the U’s are declared expectations.

The combinatorial auction proves dominant truthful reporting with Clarke-pivot payments over a fixed finite menu, including complementary valuations. Operational bridges address actual admitted reports and private-memory deviations under the specified substrate. A report-level inequality alone does not rule out impersonation, bypassing payment, or collusion.
], [
In a second-price auction, fix the other bids so their maximum is 6. A bidder with value 9 bids truthfully, wins, pays 6, and gets $9-6=3$.

Any alternative bid that still wins pays the same 6, so it gives the same utility. A bid of 5 loses and gives 0. Hence no deviation improves on 3. For a bidder with value 4, truthfully losing gives 0; lying enough to win gives $4-6=-2$.

These two cases explain the general threshold proof: winning above your value hurts; losing below your value gives up a profitable trade. A fixed tie rule handles equality, where the bidder is indifferent. Coalition changes to the other bids require a different argument.
], "[G], [VCG], [ME]")


#entry("P12", "Differential privacy: bound one input’s influence", [
Differential privacy bounds the influence of one protected change to a database. Choose which input change to protect: the adjacency relation $x approx y$ might mean replacing one person’s record. L(x) is the distribution of the full released output, and B any set of outputs. Then
$ epsilon>=0, quad forall x approx y, forall B, $
$ L(x)[B] <= exp(epsilon) L(y)[B] + delta. $
ε controls the multiplicative probability ratio; δ permits an additive slack. Both are nonnegative; useful bounds usually have $delta<1$. Pure differential privacy means $delta=0$. Symmetric adjacency supplies the reverse inequality by swapping x and y. This is different from requiring equal output laws for all distinct databases.

If each next release satisfies $(epsilon,delta)$ privacy for every fixed preceding transcript, k releases give a $(k epsilon,k delta)$ bound. Dovetail’s general approximate-composition theorem here uses a finite set of possible outputs at each release; its pure-privacy results allow broader discrete laws. The observed transcript must include all declared public information.

The private-selection service proves privacy of its adaptive transcript with a persistent query budget and exact answer kernels. The adjacency replaces one complete record. Releasing an extra sampler statistic or resetting the budget changes the observation law, so the theorem must be reconsidered rather than applied only to the final answer.
], [
Use randomized response: report the true bit with probability $3/4$ and flip it with probability $1/4$. For event $B={1}$,
$ frac(L(1)[B], L(0)[B])=frac(3/4, 1/4)=3. $
For $B={0}$ the reverse ratio is 3. The only other events are the empty set and the whole output space, where the inequalities are immediate. Thus all events satisfy pure differential privacy with $epsilon=ln 3$.

With two independent releases, event “both answers are 1” has probabilities $9/16$ and $1/16$. Its ratio is 9. Two answers therefore do not retain the one-answer budget $ln 3$; their bound is $ln 9=2 ln 3$.
], "[PV], [DP], [DPA], [RR]")


#entry("P13", "Finality: keep established facts established", [
Finality says that a finalized fact remains finalized at every later point. For identifier k and value v:
$ forall t,u, t<=u => $
$ "finalized"(rho(t),k,v) => "finalized"(rho(u),k,v). $
This definition does not by itself prevent finalizing a second, conflicting value. Combine it with agreement or a uniqueness invariant for the same k. It also says nothing about how quickly finalization first occurs.

Dovetail supplies this generic predicate and persistent-decision reasoning in its consensus developments. An append-only finalized prefix can instantiate it by making k a slot and v its value.

Probabilistic chain confirmation needs a different conclusion, such as “the probability of a future conflict with this confirmed prefix is at most β,” under a specified path law. The isolated Bitcoin mining-race results do not establish complete adversarial network consensus or unconditional deterministic Bitcoin finality.
], [
At time 4, slot 12 becomes finalized with value 7. A valid later trace keeps the fact $(12,7)$ in its finalized set, even while the protocol works on slot 13. Removing $(12,7)$ after a restart violates finality.

There is a subtler case: suppose time 5 adds $(12,8)$ while keeping $(12,7)$. Every old finalized fact persists, so the displayed persistence formula still holds. Yet the system now has conflicting finalized values.

To exclude this, add the uniqueness requirement
$ "finalized"(s,k,v) and "finalized"(s,k,w) => v=w. $
Persistence answers “can an established fact disappear?” Uniqueness answers “can conflicting facts coexist?” A useful settlement specification usually needs both.
], "[T], [B], [Q]; probability boundary: [E]")


#entry("P14", "Availability: resolve each eligible request", [
Availability requires every qualifying request to receive its own eventual outcome. For request identifier r:
$ forall r,t, "requested"(r,rho(t)) => $
$ exists u>=t, "accepted"(r,rho(u)). $
Replacing “requested” with “valid and pending,” and “accepted” with “included,” gives the library’s censorship-resistance form. A response for a different request cannot witness this obligation.

This is stronger than saying the service completes some operation eventually. Define validity, admission rights, cancellation, and the lifetime of identifiers carefully. Requests that cannot all be accepted, such as competing purchases of one item, need a response predicate allowing justified rejection rather than universal acceptance.

These predicates state a requirement for a selected request and response pair. Each protocol must prove the chosen instance under its transport, scheduling, capacity, and economic premises. Weak fairness can support eventual progress, but it supplies no fixed upper latency bound. Responsive participants can still return dishonest data.
], [
At time 0, two valid requests r and s enter a queue. Request s completes at time 1, but r remains pending forever.

The statement “some request eventually completes” is true. Per-request availability is false: choose r and $t=0$ in the formula. There is no later time u at which r is accepted.

If the requests instead compete to buy the same unique item, requiring both purchases to be accepted is inconsistent with no double sale. A suitable requirement is that each valid request eventually receives either success or a justified rejection. Formalization forces this choice before a proof can make the service look available.
], "[T], [AS], [AC]")


#entry("P15", "Participation: do at least as well as opting out", [
Participation should be at least as good as the specified outside option. For recommended strategy profile $sigma^*$ and outside payoff $o_i$:
$ forall i, U_i (sigma^*) >= o_i. $
A type profile lists everyone’s private values. Ex-post individual rationality holds for each such list; interim rationality averages over others’ unknown values while fixing one’s own; ex-ante rationality averages before anyone’s value is learned. These are different promises.

The combinatorial auction proves nonnegative truthful payoff when the participant’s valuation is nonnegative on the fixed feasible menu. Shared infrastructure bounds the charge of a served truthful participant by its service value.

The outside option need not be zero. Joining fees, communication costs, locked funds, and delay can change it or the utility being compared. Incentive compatibility implies participation only when an available abstention deviation yields at least that outside payoff at the participation stage under consideration.
], [
A participant values the received service at 9 and pays 6. Its modeled payoff is 3. Relative to an outside option of 0, participation is individually rational because $3>=0$.

Now suppose participating costs an additional nonrefundable fee of 4. The payoff becomes $9-6-4=-1$, so individual rationality fails. Alternatively, keep the payoff 3 but give the participant an outside opportunity worth 5; again, $3>=5$ is false.

The proof needs the payoff and outside option at the same decision point. A fee already paid before the modeled choice may be sunk; a fee incurred by choosing to join is part of that participation comparison.
], "[G], [VCG], [CS]")


#entry("P16", "Welfare: maximize value over feasible outcomes", [
Allocation quality requires comparison with a declared feasible set. For a nonempty finite menu $cal(F)$ and reported valuations $b_i$:
$ a^* (b) in cal(F), quad forall a in cal(F), $
$ sum_(i in N) b_i (a) <= sum_(i in N) b_i (a^* (b)). $
This is reported-value efficiency. It becomes true-value efficiency when $b_i=v_i$. Welfare here means the sum of valuations. Delivery costs and externalities—effects on people other than the recipient—must be included or separately accounted for.

The finite-menu combinatorial mechanism proves exact maximization and feasibility. Its incentive proof uses a menu and tie order fixed before reports arrive. Restricting the menu changes the optimization guarantee: best in a restricted range need not be globally best among all physically possible allocations.

This notion also differs from maximizing the sum of players’ net payoffs. Transfers to an operator disappear from that sum unless the operator is included. Neither welfare maximization nor truthfulness automatically gives representation fairness or coalition resistance.
], [
There are two resources, x and y. A needs both together and values the pair at 9. B values x at 6; C values y at 5. No resource may be allocated twice.

Giving both resources to A produces value 9. Giving x to B and y to C produces $6+5=11$, so exact welfare maximization chooses B and C. Choosing the single highest individual bid would choose A and lose 2 units of value.

If the public menu permits only “both to A” or “allocate nothing,” A is optimal within that menu. The same output is not globally optimal among all feasible assignments. The feasible set in the formula tells us which of those two claims was proved.
], "[VCG], [G]; finite optimizer: [OPT]")


#entry("P17", "Representation: respect a group’s budget share", [
For public-budget allocation, let $n>0$ be the number of voters, B the budget, c(p) a project’s nonnegative integer cost, and $v_i (p)$ voter i’s nonnegative integer score. Write
$ C(T)=sum_(p in T)c(p), quad u_i (T)=sum_(p in T)v_i (p). $
An allocation W has full justified representation (FJR) if, for all nonempty voter groups S, project bundles T, and $beta in NN$:
$ n C(T)<=|S| B and (forall i in S, u_i (T)>=beta) $
$ => exists i in S, u_i (W)>=beta. $
Thus a group able to fund a jointly valued bundle using its population share must have at least one member attaining the corresponding utility level in W. The quantification includes overlapping groups.

Dovetail proves FJR, budget feasibility (total cost at most B), and exhaustiveness (no extra project fits in the unspent budget) for its integer-score budgeting rule. FJR does not promise the threshold to every group member, and it is evaluated at the supplied scores. A proved profitable-misreport example prevents reading this fairness theorem as strategyproofness.
], [
Four voters share a budget of 4. Project x costs 2 and is approved only by voters 1 and 2. Project y costs 2 and is approved only by voters 3 and 4. Project z costs 4 and is approved by nobody.

Funding only z is feasible but violates FJR. Take $S={1,2}$, $T={x}$, and $beta=1$. Then
$ n C(T)=4 dot 2=8=|S|B, quad u_1 (T)=u_2 (T)=1, $
yet both group members receive utility 0 from z.

Funding x and y gives every voter utility 1. Each voter values at most one project, so no group whose members all value the proposed bundle can demand a threshold above 1. Threshold 0 is automatic; threshold 1 is met. This verifies FJR for this complete small election, not merely for the two displayed groups.
], "[PB]")


#entry("P18", "Accountability: obtain evidence of real faults", [
Accountability requires evidence that both identifies real faults and becomes available when a violation occurs. Let $V(s)$ mark a violation, $E(s)$ list evidence available to the verifier, $B(e,i)$ mean evidence e proves identity i broke a rule, and $F(rho)$ be the faulty identities. Require $cal(R) != emptyset$ and, for every admitted trace:
$ forall t, forall e in E(rho(t)), forall i, B(e,i) => i in F(rho), $
$ forall t, V(rho(t)) => exists u>=t, e in E(rho(u)), i, B(e,i). $
The first clause excludes false accusation; the second prevents evidence that exists only in the prover’s inaccessible global history. The protocol must define what the verifier can actually obtain and check.

Dovetail defines this combined property. Reliable broadcast separately proves soundness of conflicting authenticated messages found in a receiver’s inbox. That result alone does not prove eventual evidence delivery, transferable cryptographic evidence, or causal responsibility. Proving that the violation would not have happened without i’s action needs a separate model of causation.
], [
An honest signer may endorse at most one value for a session and phase. A receiver obtains authenticated messages $(D,k,0)$ and $(D,k,1)$. The pair is evidence that D violated that rule: if D were honest, both messages could not exist. This is evidence soundness.

Suppose D sent one message to each of two isolated receivers. The proof’s global history contains both messages, but neither receiver can yet construct the pair. To claim accountability at one verifier, the protocol must eventually bring both messages there.

If an attacker can forge messages labeled D, the same evidence can falsely accuse an honest D. The evidence check therefore relies on authentication as well as the honest signer’s one-value rule.
], "[T], [B]")


#entry("P19", "Resource bounds: limit a specified cost", [
A resource claim chooses what is counted. For cumulative cost c and bound B:
$ forall rho in cal(R), forall t, c(rho(t))<=B. $
For input size n, a worst-case bound of order f(n) means there are constants a and $n_0$ such that
$ exists a>0,n_0, forall n>=n_0, forall rho in cal(R)_n, c(rho)<=a f(n). $
Here $cal(R)_n$ contains the runs for inputs of size n. A latency bound instead requires each trigger at time t to have a matching completion at some $u in [t,t+k]$. Steps become seconds only with an explicit timing interpretation.

Reliable broadcast proves an honest logical-transmission bound of $n(1+2(n-|F|))$, excluding retries and Byzantine traffic. Budgeting distinguishes API-call counts from allocation search work. An operation modeled as one call can still contain expensive computation.

Expected-cost bounds average over a specified law and are weaker than worst-case bounds. A finite expected completion time implies almost-sure termination; the converse does not hold in general.
], [
For $n=4$ replicas and one faulty identity, the honest logical-transmission bound is
$ 4(1+2(4-1))=28. $
There is at most one initial multicast, plus at most one ECHO and one READY multicast per honest replica. Each multicast counts four point-to-point transmissions, including self-delivery.

If the transport retries each logical message 100 times, the displayed bound remains 28 because retries are outside that metric. A bytes-on-the-wire bound must count them separately. Similarly, charging an auction optimizer one unit per service call says nothing about how many feasible allocations it searches inside that call. First identify the counter; then interpret its bound.
], "[T], [B], [COST], [PB]")


#entry("P20", "Refinement: preserve the abstract behavior", [
Refinement connects concrete behavior to the abstraction used in a proof. Let C and A be services with the same request/reply interface, and $pi:S_C->S_A$ a projection that maps a concrete state to its abstract representation. Define $q(s,r)=(pi(s),r)$ and require
$ pi_* mu_C=mu_A, quad q_* K_C (c,s)=K_A (c,pi(s)). $
The subscript-star applies a projection to a distribution. Here μ denotes an initial law and $K(c,s)$ the next-state/reply law for request c from s. These equations compare both. Dovetail proves the consequence for every adaptive terminating client P:
$ q_* "Run"_C (P)="Run"_A (P). $
All observations obtained from that abstract state and client result then have equal laws. A matching invariant or privacy theorem can be transported through this equality.

The service refinement and linking results are proved library theorems. An implementation must still provide their hypotheses. The broader emulation interface compares a real attacker with an ideal simulator, a program reproducing its visible effects in the abstract model. One simulator must work for all allowed surrounding programs, called contexts, up to a stated probability error. It is not automatically supplied by a protocol’s name.
], [
An abstract payment state is $(b_p,b_q,H)$. A concrete implementation adds an audit counter a. Let
$ pi(b_p,b_q,H,a)=(b_p,b_q,H). $
Each concrete call performs exactly the abstract balance/key update and increments a. A balance query returns the same balances in both services. Starting from matching projected states, every call therefore has the same projected next state and reply.

The refinement theorem extends that equality to an adaptive client: equal replies cause it to choose the same continuation law. A client that pays 3, retries, and reads balances sees $(7,3)$ in both implementations. If the concrete system exposes a as an additional public output, that extra observation needs its own comparison; the stated projection intentionally discards it.
], "[REF], [LANG], [PR]")


#study("Reading the alternatives", "Identify what becomes weaker—and what still follows", id: "comparisons")[
  Each assumption and primitive is followed by a companion example. These pages change one part of the model, show a protocol that can still operate, and explain the resulting proof. “Weaker” has two different meanings here.

  #heading(level: 2)[A weaker assumption permits more possible platforms]
  Assumption B is weaker than A when $A=>B$: every platform satisfying A also satisfies B, while B may allow others. For example, an exact initial state implies a fixed total balance, but many other states have the same total.

  A proof of $A=>G$ does not automatically prove $B=>G$. Check whether the argument really uses all of A. Sometimes G survives; sometimes the protocol must change, another premise is needed, or only a weaker guarantee remains.

  #table(columns: (1.2fr, 1.7fr), inset: 8pt, stroke: 0.4pt + rule,
    [Change], [What the companion example establishes],
    [Weaken exact initialization], [Conservation holds for every starting state with the right total.],
    [Remove scheduling fairness], [Broadcast decisions remain consistent; completion may never occur.],
    [Allow more faulty signers], [Unanimous approval stays safe with one honest signer, but any signer can block it.],
    [Allow tampered components], [Replication uses a fault bound and correct remaining components instead.])

  A replacement premise is not always logically weaker than the old one. Replication, for example, changes where trust is placed and adds machines. The examples state those remaining dependencies explicitly.

  #heading(level: 2)[A primitive can promise less or offer fewer operations]
  A *weaker contract* permits more behaviors: a channel may reorder messages, or an observer may learn more. A protocol proved for the stronger contract must be reconsidered under those additional behaviors.

  A *smaller language* removes available operations: a stateless service cannot remember calls; a fixed script cannot branch on replies. This reduces what can be expressed with that interface alone. In particular, a scheduler that only switches at yields describes fewer interleavings. Its restricted model does not establish safety under arbitrary preemption.

  #heading(level: 2)[Read the proof status along with the example]
  The comparison pages contain mathematical constructions and arguments. Notes identify existing repository results where used. Newly introduced designs are explanatory examples, not additional Lean-certified protocols. The original entries and five longer studies retain their source references.
]

#entry("A01", "Conformance: the platform follows the model", [
The implementation must perform the transitions used by the proof. For the deterministic treasury, a raw platform p supplies an actual handler; the premise is
$ forall c,s, H_p (c,s)=H_"spec" (c,s). $
A handler returns both updated state and the correctly typed reply. The equality covers every request and input state, including rejection and restart. It is stronger and more concrete than assuming “the ledger is safe.” The latter would largely restate the intended conclusion.

The registered premise treasury/atomic-durable-steps binds actual calls to the verified reference handler. For asynchronous broadcast, the analogous conformance premise requires $s_(t+1)=T(s_t,a_t)$ and the specified initial state, with authentication and persistence inside T.

Atomic execution and durable restart are part of this contract. An actual database, bank, or hardware device has not been verified just because a mathematical reference handler satisfies it. A refinement proof can replace raw equality when implementation states differ.
], [
The reference handler receives “pay 3” in state $(10,0,emptyset)$ and returns updated balances $(7,3)$ plus a success reply. An actual handler returning $(7,4)$ violates conformance even if it also replies success.

Now test a restart on a state whose paid set is ${7}$. The reference durable handler preserves that set. A platform that returns with an empty paid set also violates conformance. Its next retry may pay again.

These are operation-level checks. They explain how a conservation or replay theorem can be transferred to the platform: every concrete step must be one of the steps covered by the mathematical proof. Testing just the success bit would miss both errors.
], "[PBA], [BA], [REF]")


#entry("A02", "Initialization: start in the specified state", [
Preservation proofs need a valid starting state. The treasury separates initialization from operation conformance:
$ s_0^"actual"=s_0^"spec". $
Its specified state fixes the outcome field, paid ledger, treasury cash, and project credits. For a randomized service the natural formulation is equality of initial laws, or equality after the state projection used in refinement.

The registered premise treasury/initial-state is required with A01 for deployed conservation. The local rule “an already-paid project is rejected” needs only step conformance. That difference is reflected in the theorem dependencies.

Correct transitions cannot repair arbitrary invalid initial state: starting with extra credits or the wrong total changes the conservation statement. Likewise, initial eligibility, escrow funding, registries, and accepted reports must be represented somewhere in the input or premise inventory. Initialization is not permission to assume the final desired allocation already happened.
], [
The specified treasury starts with cash 10 and all project credits zero. Consider a platform that implements every later transition correctly but starts with cash 9.

Its total remains 9 after every payment. Correct step behavior preserves that total; it cannot establish the promised invariant “cash plus credits equals 10.” The failure is already present at time 0.

A different bad initial state might have the right total but a spurious paid key 7. Conservation could hold while request 7 is wrongly rejected. Equality with the full specified initial state is stronger than checking only the starting balance. Which fields need exact initialization depends on the conclusion being transferred.
], "[PBA], [REF]")


#entry("A03", "Membership: preserve identities and reports", [
An authenticated identity belongs to its verified actor; entering another name must not confer that actor’s powers. In the shared-infrastructure model, let v be fixed true values, C the deviating coalition, and L(v,C) a law of admitted reports b and served outcomes W. An admitted report is one accepted as binding by the service. The condition on outcomes of positive probability is
$ forall (b,W) in "supp"(L(v,C)), forall i in.not C, b_i="some"(v_i). $
Here some(v) means a present report with value v; none would mean no report. Thus the coalition cannot alter or suppress outsiders’ truthful accepted reports. The identity set and public resource requirements are fixed model inputs.

This is admission/fixed-authenticated-outsiders. Network models instead enforce authenticated sender provenance in their transition guards.

A Sybil attack creates extra identities for one real actor. Authentication does not rule it out: one actor creating several admitted economic identities changes the model. The displayed premise also relies on truthful outsiders; it is more specific than unforgeable signatures alone. If registration, abstention, or outsider reports can vary, the theorem must expose those possibilities.
], [
In a cost-sharing service, true values are $(v_A,v_B,v_C)=(9,8,1)$. Let the deviating coalition be just ${A}$. Every admitted outcome must still have $b_B=8$ and $b_C=1$ under this assumption. A may vary its own report; it may not overwrite B’s report with 0 to remove B from service.

Suppose A instead registers two identities, A₁ and A₂. A service that divides a cost equally among identities can now produce different charges. The original fixed-identity theorem says nothing about whether that registration attack is possible.

Authenticated membership therefore has two relevant questions: who owns an admitted identity, and how many economic identities a real actor may obtain. A signature addresses the former, not automatically the latter.
], "[CSA], [BA], [PR]")


#entry("A04", "Fault bounds: enough participants remain honest", [
Fault tolerance has an explicit threshold. Reliable broadcast uses a static faulty set F and parameter f with
$ |F|<=f, quad n>3f. $
Here n is the participant count. A quorum is a set of distinct participants large enough to authorize a protocol step. For two quorum sets $Q_1,Q_2 subset.eq N$, a reusable intersection condition is
$ |Q_1|+|Q_2|>n+|F| => (Q_1 inter Q_2) ∖ F != emptyset. $
The right-hand conclusion is derived by counting; it is not a separate premise. Agreement additionally requires the common honest signer not to endorse conflicting values in the relevant instance.

Broadcast names its threshold membership/byzantine-bound. Its guarantees quantify over every allowed behavior of those faulty identities.

A threshold is not a claim that a deployment meets it. Static membership and static faults exclude some adaptive-corruption and reconfiguration scenarios. Other protocols may use different quorum systems or fault inequalities; the broadcast bound should not be imposed on every mechanism.
], [
With seven replicas and fault bound $f=2$, the broadcast condition holds because $7>3 dot 2$. An ECHO quorum has $n-f=5$ members. Two sets of five in a universe of seven intersect in at least three:
$ |Q_1 inter Q_2| >= 5+5-7=3. $
For example, take $Q_1={1,2,3,4,5}$ and $Q_2={3,4,5,6,7}$. Even if 3 and 4 are faulty, 5 is honest. If honest replicas never ECHO two values, these quorums cannot support conflicting values.

With three faulty identities, the entire intersection could be faulty. The set-counting fact is unchanged, but the inference “there is an honest common signer” fails. That is the exact point at which this proof uses the threshold.
], "[BA], [Q]")


#entry("A05", "Observations: include everything visible", [
A privacy proof requires a faithful account of everything visible. The reusable one-state hardware condition has public projection p (the fields allowed to be public) and observation o (what is actually seen):
$ forall s,s', p(s)=p(s') => o(s)=o(s'). $
It says equal public state gives equal outward observations. The protected-register example makes code and version public, leaving the payload outside that projection.

Hardware names this hardware/observation-boundary. The stronger private-selection service boundary states $L_"actual" (x)="Run"_"service" (x)$ for its full public transcript and client output. Its named premise execution/budgeted-complete-public-view also fixes mediation through the persistent budgeted service.

The one-state equation alone does not imply trace privacy. Future outputs, timing, ordering, logs, retained attacker memory, and budget resets may distinguish executions. A physical observation boundary must cover the channels claimed by the theorem; a smaller projection proves only a smaller privacy statement.
], [
Consider states $s_0=("code"=7,"version"=4,"secret"=0)$ and $s_1=(7,4,1)$. Their public projection is the same pair $(7,4)$.

An observer that receives only the version sees 4 in both cases, satisfying the one-state condition. An observer that receives the secret’s parity sees 0 versus 1 and violates it.

There can also be a trace leak: both states eventually return the constant reply “OK,” but one does so after one visible tick and the other after two. Equal reply values do not make the timed transcripts equal. If time is visible to the intended attacker, the full observation must include it. This example explains why a state-field hiding argument alone is incomplete.
], "[AC], [HA], [DPA]")


#entry("A06", "Randomness: use the proved private distribution", [
The actual answer kernel must match the proved distribution. A kernel is an input-indexed probability distribution. For database x and query q, private selection registers
$ "Answers"_p (x,q)=K_"proved" (x,q). $
For positive integer weights, the proved rational-weight kernel is
$ K_"proved" (x,q)(j)=frac(w_j (x,q), sum_l w_l (x,q)). $
Here j indexes an output and the denominator adds all output weights. Weights (3,1), for example, give probabilities $(3/4,1/4)$. Exact sampler equivalence is a mathematical result; the equality with the external response law is a deployment premise.

*Freshness.* Repeated calls use probabilistic sequencing. Given an attainable past transcript h, an admitted query q before budget exhaustion again has answer law $K_"proved" (x,q)$, with the specified state update. Exhausted calls return a deterministic refusal. This fixes the distribution given earlier observations. Checking a marginal, one call considered in isolation, is weaker.

sampling/exact-private-randomness supplies the answer-law equality; execution/budgeted-complete-public-view supplies the whole service execution law. Together they justify repeated private sampling and the declared leakage boundary. Marginal uniformity alone permits correlated or reused coins that can invalidate privacy.
], [
Choose a uniform bit K. Release two bits $Y_1=K$ and $Y_2=K xor b$, where b is secret. For either value of b, each individual release is uniform: checking only the two marginal distributions would find no leak.

But their joint outcomes are
$ b=0: (0,0),(1,1); quad b=1: (0,1),(1,0), $
each with probability $1/2$. The observer recovers $b=Y_1 xor Y_2$.

Replacing the reused K in the second release with a fresh independent bit gives all four pairs with probability $1/4$, regardless of b. Freshness concerns the conditional law after earlier observations, not just whether each draw looks uniform when examined alone. A service execution law is needed to express that distinction.
], "[DPA], [DP], [LANG]")


#entry("A07", "Fairness: pending honest work eventually runs", [
Progress can require the scheduler eventually to perform a task that stays enabled. For an honest task a and asynchronous execution $(s_t,a_t)$, weak fairness is
$ forall a,t, (forall u>=t, "enabled"(s_u,a)) => $
$ exists u>=t, a_u=a. $
Broadcast uses this separately for honest-message delivery tasks and honest local-processing tasks. Restricting a to the correct task class is essential: the premise does not require a faulty sender to cooperate.

asynchronous-progress combines network/eventual-honest-delivery and participants/fair-local-processing. These registered premises are unnecessary for agreement but used for totality and valid-source progress.

*Bounded alternative.* A stronger responsiveness contract requires a matching response within $[t,t+d]$ of each request. It implies eventual responsiveness. Weak fairness gives no uniform d, and either response contract is compatible with a dishonest response value. Correctness of the response remains a separate conclusion or premise.
], [
An honest message is in the pending queue at time 2. It stays deliverable until the scheduler delivers it. Weak delivery fairness excludes a schedule that postpones it forever.

It permits delivery at time 3, time 100, or time one million: every such wait is finite. A proposed theorem “the message arrives within five steps” therefore cannot follow from this premise alone.

After delivery, the recipient’s processing task may be continuously enabled. Network fairness does not force the CPU scheduler to run it. Broadcast progress uses a second fairness premise for that local task. The two premises correspond to two actual waiting points in the execution: reaching the inbox and acting on its contents.
], "[AS], [BA], [AC]")


#entry("A08", "Integrity: interference preserves protected fields", [
A protected component may assume that adversarial interference preserves specified projections. Let $J(s,a)$ be the state after interference a. For protected code c and data d:
$ forall s,a, c(J(s,a))=c(s), quad d(J(s,a))=d(s). $
Authorized protocol operations may change these fields; the displayed equations concern the adversarial interference interface only. Integrity of the declared projection says exactly which changes are excluded.

hardware/code-integrity and hardware/data-integrity are separately named and bannable. In the protected-register example, data integrity is sufficient to preserve a just-written value through the following interference operation. Code integrity does not need to be assumed for that particular theorem.

Preserving code and data says neither that execution occurs nor that the data is secret. It also need not constrain a separate version counter. The untampered-hardware package adds A09; the confidential-hardware package separately supplies an observation premise. These are model contracts, not a claim about a physical trusted execution environment (TEE), such as a protected processor enclave.
], [
Let protected state be $(c,d,v)=(7,12,4)$: code identifier 7, payload 12, version 4. Consider three interference operations:
#table(columns: (1fr, 1fr), inset: 6pt, stroke: 0.4pt + rule,
  [Result], [Which integrity equation fails?],
  [$(8,12,4)$], [Code preservation],
  [$(7,13,4)$], [Data preservation],
  [$(7,12,3)$], [Neither of these two])
The third operation preserves code and data but rolls back the version. A separate no-rollback condition excludes it. An operation that prints 12 while leaving all fields unchanged satisfies all three preservation conditions; a secrecy condition must constrain that observation. The projections make these distinctions checkable.
], "[AC], [HA]")


#entry("A09", "No rollback: versions cannot move backward", [
Restoring an old authentic state can undo a replay ledger or privacy budget. With version projection v and interference J, the reusable no-rollback condition is
$ forall s,a, v(s)<=v(J(s,a)). $
The atomic register increments its version on a successful authorized update. This premise then ensures that subsequent interference cannot take the version below that incremented value.

hardware/no-rollback is independent of code integrity, data integrity, and confidentiality. The versioned-store primitive models a globally shared register for clones of the same identity; an independent counter in each clone would be weaker.

Version monotonicity alone does not bind the stored payload to that version, prevent malicious version increases, ensure availability, or hide the value. A faithful durable store needs the corresponding operation and state-binding contract. The sealed-snapshot primitive deliberately allows authentic rollback, demonstrating why a valid seal does not establish freshness.
], [
A successful payment records key 7 and advances the version from 5 to 6. Restoring the old state at version 5 would make the key disappear. The no-rollback inequality rejects that interference because $6<=5$ is false.

Now imagine a more malicious operation: it removes key 7 but sets the version to 7. The inequality $6<=7$ holds, so version monotonicity alone permits it. Payload integrity or a contract binding each version to its authenticated state must rule it out.

This is why a monotone counter is useful but not sufficient by itself. The intended durable-store primitive combines the counter change and payload update in one defined operation; its implementation must preserve that combination.
], "[AC], [HA], [ST], [HW]")


#entry("A10", "Utilities: model the payoffs users actually get", [
Incentive and coalition theorems compare the modeled payoffs. Shared infrastructure assumes that actual utility equals the value of full service minus its prescribed charge. For served set W:
$ u_i^"actual" (v,W)=cases(v_i-p_i (W) & "if" i in W, 0 & "otherwise"). $
True values and public service needs are fixed before taking expectations over a coalition’s randomization. This is the excludable-service model, in which access can be withheld: unserved participants get no benefit from others receiving service.

economics/excludable-value-without-side-transfers equates raw actual utilities to the verified utility function. The package excludes resale, externalities, additional costs, and side transfers insofar as they would change that equality.

Bribes can make a deviation attractive to a coalition even when one member initially loses. A no-Pareto-gain theorem under this assumption is not transferable-utility resistance. Agreements made before private values are learned require expectations over those unknown values as well; this is a separate Bayesian comparison. The payoff equation, not an informal word such as “rational,” determines what the result establishes.
], [
One shared resource costs 12. Values are $(9,8,1)$. Truthful cost sharing serves A and B at 6 each, giving utilities $(3,2,0)$.

C now reports 4, so all three are served at 4 each. Before side payments, true utilities are $(5,4,-3)$. C loses, so this is not a Pareto improvement.

Allow A and B each to transfer $3/2$ to C. Utilities become
$ (5-3/2,4-3/2,-3+3)=(7/2,5/2,0). $
All three weakly improve and A and B strictly improve. Transfers sum to zero, but they change which coalition deviations are acceptable. The no-side-transfer utility assumption excludes this payoff modification. Dropping it changes the theorem’s truth, not merely its wording.
], "[CSA], [CS], [G]")


#entry("R01", "Service calls: update state and return typed replies", [
An interface consists of a request set C and a reply family $R(c)$ depending on the request. A service supplies state space S, initial law $mu_0$, and
$ K_c : S -> cal(D)(S times R(c)). $
A client calls c and chooses its next program from the returned reply. If k is this continuation, interpretation is
$ ⟦"call"(c,k)⟧_s = K_c (s) >>= ((s',r) mapsto ⟦k(r)⟧_(s')). $
The new service state persists across subsequent calls. Complete execution first samples $s$ from $mu_0$ and returns a law on final state together with client result.

The typed client/service language supplies this semantics and induction principles. Clients see replies, not arbitrary service state. Authorization, malformed or unaffordable request handling, and resource enforcement belong inside the service transition. A reply type depending on the request prevents type mismatches; it does not authenticate the caller.
], [
A payment interface has two request forms. “Pay key 7, amount 3” returns a Boolean; “read balances” returns a pair of numbers. Starting from $(10,0,emptyset)$:
$ "pay"(7,3) -> "true", quad "balances" -> (7,3). $
The second call runs against the state produced by the first. It does not restart the ledger at $(10,0)$.

The client can branch on the payment reply—for example, read balances after success and stop after rejection. It still cannot inspect the paid-key set except through requests the interface provides. Types determine which reply each request can produce; the handler’s guard determines whether the caller is allowed to move money.
], "[LANG], [I]")


#entry("R02", "Random choice: sample and continue execution", [
Finite random choice (finite support means finitely many possible outcomes) selects $z in {0,dots,m-1}$ according to a normalized law p and continues with $k(z)$:
$ ⟦"sample"(p,k)⟧_s = p >>= (z mapsto ⟦k(z)⟧_s). $
Returning a value changes no service state, and sequencing preserves state:
$ ⟦"return"(x)⟧_s=delta_((s,x)), $
$ ⟦P; k⟧_s = ⟦P⟧_s >>= ((s',x) mapsto ⟦k(x)⟧_(s')). $
The brackets mean the program’s final state/result law; bind $>>=$ sequences random steps. A continuation can depend on sampled values and previous replies, so later requests may be adaptive. The equations are the probabilistic meaning of that control flow.

The client language has finite-support sampling; local-process semantics additionally admits general discrete laws. These are mathematical distributions, which need not be computable from their definition. Exact executable sampling requires its own construction, as in the rational-weight sampler. Reusing a hidden random seed is a different stateful operation from drawing fresh coins each time.
], [
Flip a fair coin. On 0, pay 2 using key 7; on 1, pay 4 using key 7. Then read balances. Starting with 10, the complete state/result distribution has two outcomes:
$ ((8,2,{7}),(8,2)) " with probability " 1/2, $
$ ((6,4,{7}),(6,4)) " with probability " 1/2. $
The first component is service state; the second is the client result. The chance that the payee receives at least 3 is $1/2$.

Sequential composition first chooses the branch, then runs that branch against the current state. It does not average the states into $(7,3)$. Expected values are quantities computed from the final law, not extra execution outcomes.
], "[LANG], [PROC], [DP]")


#entry("R03", "Local processes: retain memory between steps", [
A continuing participant keeps memory between activations. For private input $theta_i$, view $o_i (h)$ of history h, and memory $m_i$, its controller supplies
$ m_i^0 ∼ nu_i (theta_i), quad (a_i,m'_i) ∼ k_i (theta_i,o_i (h),m_i). $
Here $nu_i$ is the initial-memory distribution and $k_i$ chooses the next action/memory pair; $∼$ means “is drawn from.” When inactive, it retains $m_i$ and emits the substrate’s idle action. A local program can observe the supplied view, sample, emit an action, or wait. Multiple observations within one activation read the same supplied view.

A coalition process instead has one joint kernel
$ k_C : Theta_C times O_C times M_C -> cal(D)(A_C times M_C), $
with pooled member views, joint actions, and shared memory. This admits correlated behavior without pretending independent random choices provide that power.

Compilation to private-memory controllers preserves the execution law. Every semantic controller can be represented at this level; this is an expressiveness result, not compilation of arbitrary probability kernels into executable machine code. Memory and observation access remain explicit.
], [
A retrying client remembers the request key. Its memory starts as “unused.” On its first activation, it sends payment key 7 and stores “waiting for key 7.” If no acknowledgment arrives, the next activation resends key 7 rather than inventing a new key. Once it observes success, it stores “done.”

The remembered key connects two activations separated by arbitrary scheduling delays. A controller that forgets it and allocates a fresh key would request a second operation instead of retrying the first.

For a coalition, joint memory can hold one shared coin. Two members can then produce $(0,0)$ or $(1,1)$, each with probability $1/2$. Two independent fair controllers instead also produce $(0,1)$ and $(1,0)$. The coalition interface represents the first distribution directly.
], "[PROC], [C]")


#entry("R04", "Scheduling: choose the next asynchronous action", [
An asynchronous protocol has no assumed fixed message delay. It specifies initial state $s_0$ and a total transition function $T:S times A->S$. A schedule chooses labeled actions $a_t$, yielding
$ rho(0)=s_0, quad rho(t+1)=T(rho(t),a_t). $
Actions can mean local processing, delivery, or a fault. Invalid or unavailable actions may leave state unchanged (stutter) or return a rejection, according to T. Full-history adaptive schedules are represented by their resulting action sequences; no random or memoryless scheduler is imposed.

Dovetail supplies execution construction, invariant induction, and weak-fairness progress rules. Its arena and scheduler adapters relate particular executions to other semantic layers. In the concurrent interpreter, a scheduled task executes one operational step.

Fairness is a separate restriction on schedules, not part of the transition definition. Step count is an abstract time index; a model of clocks or transport delay is needed for wall-clock statements. An explicit scheduler can also leak secrets through timing if its observation powers are too strong.
], [
Suppose one action sends a message, another delivers it, and a third processes it. A schedule may choose
$ "send", "idle", "idle", "deliver", "process". $
The states successively record a pending message, the same pending message twice, an inbox entry, and finally a processed result. Each change is obtained by applying T to the preceding state and selected action.

A different schedule can choose idle forever after sending. The execution constructor still describes that trace correctly. Whether it belongs to the runs allowed by a liveness theorem depends on an explicit fairness premise. Safety can often be proved for both schedules because an idle step preserves the invariant.
], "[AS], [CON], [C]")


#entry("R05", "Provenance: accept messages from genuine issuers", [
An issued key/message pair records an authentic signing action. The ideal signature interface tracks these pairs in I and attacker-controlled, or compromised, keys in F. Acceptance is defined by
$ "Verify"_(I,F) (k,m) <=> (k,m) in I or k in F. $
Consequently,
$ k in.not F and "Verify"_(I,F) (k,m) => (k,m) in I. $
This is an ideal provenance property: a message accepted under an uncompromised key must have been issued. Once a key is compromised, the ideal verifier permits arbitrary messages under that key.

The repository contains this predicate and its provenance theorem. It is not a concrete signature algorithm, cryptographic reduction, or complete signing service. The surrounding protocol must model who can issue or compromise keys and how authentic messages enter the state.

Repeated verification of the same pair succeeds, so replay protection is deliberately absent. Nor does the pair alone bind a session, role, or transaction unless that information is included in m. Reliable broadcast also uses authenticated transport with its own, receiver-local evidence boundary.
], [
Let the issued set contain $(A,"pay:7:3")$ and let no key be compromised. Verifying that pair succeeds. Verifying $(A,"pay:7:4")$ fails because the altered message was not issued.

If A’s key is placed in the compromised set, both pairs are permitted by the ideal acceptance rule. This models the loss of authenticity after compromise without pretending to implement cryptographic key theft.

Verifying the original pair twice succeeds twice even without compromise. The issued-set test establishes provenance, not novelty. A payment protocol must still bind the string to the payer, payee, session, and replay key, and must enforce the one-effect rule separately.
], "[PR], [B]")


#entry("R06", "Versioned storage: reject stale updates", [
The register stores version v and payload x. A caller supplies expected version e and replacement y. One atomic operation is
$ "advance"((v,x),e,y)=cases(((v+1,y),"true") & "if" e=v, ((v,x),"false") & "otherwise"). $
A successful claim increments the version and binds it to the replacement value. A second operation expecting the old v is rejected. The state’s version never decreases under this operation.

The version-store primitive initializes at $(0,x_0)$, leaks the resulting version, and charges one unit for an invocation. Its modeled host interference leaves state unchanged, leaks the current version, and charges zero. A separate Boolean claim-once operation marks a claim used and rejects its second effect.

This is a globally shared atomic object for all clones using the identity. It is stronger than authenticated sealing. Atomicity, persistence, and state binding are provided by this ideal transition model; an actual storage system needs a proof or explicit premise connecting its behavior to this model.
], [
Start with register state $(v,x)=(4,10)$. Two callers have read version 4. The first proposes value 7:
$ "advance"((4,10),4,7)=((5,7),"true"). $
The second still expects 4 and proposes 6:
$ "advance"((5,7),4,6)=((5,7),"false"). $
It cannot silently overwrite the first update. It may read the new version and submit a new operation expecting 5, but that is another claim.

To prevent duplicate effects, bind their authorization to the successful version claim. Two independent cloned registers starting at version 4 could both succeed; the primitive’s shared identity-wide state is what prevents that outcome.
], "[ST], [HW], [PR]")


#entry("R07", "Sealed snapshots: restore authentic saved values", [
Sealing preserves authentic saved values while giving the host an explicit restore power. State is $(x,L)$: current value x and a list L of snapshots.
$ "save"((x,L),y)=(y,y::L), $
$ "restore"((x,L),y)=cases((y,L) & "if" y in L, (x,L) & "otherwise"). $
The notation $y::L$ prepends y to list L. Saving replies with the unit value: a reply carrying no information beyond completion. The primitive leaks snapshot count and a success flag, and charges one unit for saving or attempting a restore. The initial snapshot list contains the initial value.

The repository proves that restoring a listed snapshot preserves authenticity and gives an explicit authentic-rollback example. Payload confidentiality is modeled through the declared outward leakage, not established for a physical enclave.

No version freshness follows: save 1 after 0, then restore 0, and the old authentic value becomes current. Adding replay-sensitive payments or privacy accounting therefore requires a stronger durable-state contract. The attack interface is an intentional part of the primitive, not an implementation defect hidden from its user.
], [
Start with current value 0 and snapshot list $[0]$. Saving 1 gives
$ (0,[0]) -> (1,[1,0]). $
A host restore of 0 is accepted because 0 occurs in the snapshot list:
$ "restore"((1,[1,0]),0)=(0,[1,0]). $
The restored value is authentic, but old. A restore of 2 is rejected because 2 was never saved.

If the value represents a paid-request set, an old authentic snapshot can forget a recent payment. Sealing establishes “this was a legitimate saved value”; it does not establish “this is the latest saved value.” The versioned-store primitive is needed when freshness is part of the intended contract.
], "[HW]")


#entry("R08", "Channels: enforce access and queue order", [
A capability is permission to access an object. Each task a has a set $C_a$ of channels it may access; each channel c has a message queue $Q_c$. FIFO means first in, first out. Sending a message m has the effect
$ Q'_c = Q_c ++ [m] quad "if" c in C_a, $
Here $++$ appends lists, so the message joins the tail. Sending returns true; otherwise it leaves the queue unchanged and returns false. Receiving with the capability removes and returns the head of a nonempty queue. An empty or unauthorized receive returns none.

Channel allocation creates a fresh empty queue and grants its creator the capability. A task can grant channel c to an allocated recipient b only if $c in C_a$; then $C'_b=C_b union {c}$.

These rules are enforced by the concurrent interpreter, with freshness and authorization lemmas. Numeric knowledge of a channel identifier is insufficient. Receive is nonblocking: none can mean an empty queue as well as lack of permission. These are modeled shared FIFO queues; authenticated network delivery, confidentiality against other observers, fairness, and lossy transport need their own semantics.
], [
Task A allocates channel 0. Its capability set becomes ${0}$; B’s remains empty. B guesses the number 0 and tries to send x: the operation returns false and the queue remains empty.

A grants capability 0 to B. B can now send x and then y, giving queue $[x,y]$. A’s next two receives return x and y in that order, leaving the empty queue. A third receive returns none.

The example separates naming from authority. Both tasks may know the number 0, but only a capability authorizes access. An empty authorized receive and an unauthorized receive both return none here; neither blocks waiting for a future message.
], "[CON]")


#entry("R09", "Tasks: spawn a child and join its result", [
Spawning creates a fresh task b running the supplied child program and records
$ "parent"(b)=a, quad "owner"(b)="owner"(a), quad C_b=C_a. $
The parent receives b’s identifier. Joining b from a returns the completed result when available. If b is a live unfinished child of a, the join step stutters. An unauthorized join or an owned child absent from both live and completed tasks returns none.

A principal is an identity whose authority is checked, such as a user owning several tasks. Restricting execution by principal enforces ownership:
$ "step"_p (s,a)=cases("step"(s,a) & quad "if" "owner"_s (a)=p, delta_s & quad "otherwise"). $
These are distribution-valued steps. Task identifiers alone do not confer a right to run another principal’s code.

The interpreter supports spawn, join, yield, and iteration, with dynamically growing task and channel sets. Economic principals remain fixed. Creating tasks is not the same as creating new voting identities. A scheduler can still starve a child, so joining needs progress premises to guarantee completion.
], [
Task A, owned by principal P, spawns child B. B inherits P and A’s capabilities. A immediately joins B, but B is still running, so that step leaves the state unchanged.

The scheduler next runs B until it finishes with value 42. When A joins again, it receives 42 and continues. An unrelated task C trying to join B receives none because B’s recorded parent is A.

If the scheduler repeatedly runs only A’s blocked join, B never finishes. The ownership and join rules remain correct throughout; completion fails because the child was starved. This gives a concrete reason to keep runtime safety and scheduling progress as separate obligations.
], "[CON]")


#entry("R10", "Linking: implement calls with smaller programs", [
Linking replaces each high-level request c with an implementation program $J(c)$ over a lower-level service S. Define an induced high-level service by
$ K_"impl" (c,s)=⟦J(c)⟧_s. $
Its state and initial law are exactly those of S. The central linking theorem is
$ "Run"_S ("link"(P,J))="Run"_("impl"(S,J)) (P). $
It holds for every adaptive terminating client P and compares the entire final state/result law. It therefore preserves any observation obtained by applying the same projection to both sides.

Linking and sequential composition are actual language constructors with proved interpretation laws. Disjoint parallel services additionally use product state and interleaved calls; shared storage must be represented explicitly.

The equality relates two interpretations of the supplied implementation J. It does not establish that J meets an independently specified ideal service, which needs a refinement proof. It also does not by itself make a multi-call implementation atomic when translated into a concurrently interleaved execution model.
], [
Define a high-level request “pay 3 under key 7 and return balances.” Implement it using two lower-level calls: first payment, then balance query. Starting with $(10,0,emptyset)$, the implementation returns $(7,3)$ and leaves key 7 recorded.

Linking a client replaces its high-level call with those two lower calls. The linking theorem says this has the same final state/result law as running the original client against the service whose handler is defined by that two-call program.

If a separate task can transfer money between the two lower calls, the returned balance might change. The serial linking theorem does not itself rule out that interleaving. To claim atomic behavior in a concurrent implementation, model the interleaving and prove the additional refinement.
], "[LANG], [REF]")

#study("Protocol study 1 / requirements and construction", "Payment service: retry without paying twice", id: "payment")[
  *The problem.* A client sends a payment request, loses the reply, and retries. We want to preserve money and avoid charging twice, while permitting the client to choose any sequence of requests.

  #table(columns: (1fr, 1.65fr), inset: 8pt, stroke: 0.4pt + rule,
    [Requirement], [Mathematical claim],
    [Conservation], [$b_p+b_q=F$ after every call.],
    [No overdraft], [$b_p,b_q>=0$.],
    [At-most-once effect], [A successful key cannot cause another transfer.],
    [Useful execution], [With $F=10$, paying 3 and retrying returns balances $(7,3)$.])

  *Available operations.* One atomic service holds both balances and a durable successful-key set H. A client can invoke payment or balance-query operations. The two economic accounts are fixed; adding arbitrary callers would require an authorization rule.

  #heading(level: 2)[Define the guarded payment and balance-query handlers]
  Initially $s_0=(F,0,emptyset)$. A payment request $(k,a)$ is processed as follows:
  $ "handle"(s,"pay"(k,a))=cases(
    ((b_p-a,b_q+a,H union {k}),"true") & quad "if" k in.not H and a<=b_p,
    (s,"false") & quad "otherwise".
  ) $
  A balance query returns $(s,(b_p,b_q))$. The request type determines which reply type is expected. The Boolean means “a new transfer occurred,” so a rejected retry does not deny the earlier payment.

  #heading(level: 2)[Write “pay, retry, read” as a client program]
  Using the call/continuation language, the retry client is
  $ "call"("pay"(7,3), lambda r_1. $
  $ quad "call"("pay"(7,3), lambda r_2. $
  $ quad quad "call"("balances", lambda b. "return"(b)))). $
  Here $lambda r.P$ means “after receiving reply r, continue with P.” This client ignores both payment replies. Evaluating against initial funds 10 gives states
  $ (10,0,emptyset) -> (7,3,{7}) -> (7,3,{7}), $
  then a balance reply $(7,3)$. This calculation is an execution example. The next page proves the accounting guarantee for arbitrary clients, including ones that inspect replies before choosing another request.
]

#study("Protocol study 1 / proof", "Payment proof: conserve funds and remember keys")[
  #heading(level: 2)[1. Check the ledger equation for each handler branch]
  Define $"total"(s)=b_p+b_q$. A rejected payment or a balance query leaves the state unchanged. For a successful payment, the guard supplies $a<=b_p$, hence
  $ "total"(s')=(b_p-a)+(b_q+a)=b_p+b_q="total"(s). $
  The guard also prevents a negative payer balance; the payee only receives a nonnegative amount. Thus all three handler cases preserve the required state predicates.

  #heading(level: 2)[2. Lift the invariant through calls, samples, and returns]
  Let $⟦P⟧_s$ be the law of final state/result pairs for a client program P starting at s. Prove the following by induction on the program’s interaction tree:
  $ forall (s',r) in "supp"(⟦P⟧_s), "total"(s')="total"(s). $
  The interaction tree branches over replies or random choices and ends at return nodes. A return leaves s unchanged. A call first runs a total-preserving handler and then a continuation covered by the induction hypothesis. A sample chooses a continuation; every possible continuation preserves the same total, so every supported outcome of their mixture does too. Starting at $s_0$ gives total F.

  #heading(level: 2)[3. Show that no later operation removes a successful key]
  Every handler step satisfies $H subset.eq H'$. A success with key k inserts k; no later operation removes it. The same induction on clients proves that an arbitrary intervening client preserves membership of k. Any later payment with k therefore takes the rejection branch, whatever amount it carries.

  This proves protection across intervening operations, not just two adjacent identical calls. It also shows the exact restart obligation: restart must preserve the key set. A restore that forgets k invalidates the membership argument.

  *What has been proved.* For every adaptive randomized terminating client, all supported final states conserve funds. Already successful keys are rejected even after arbitrary intervening client operations. The specific retry client returns $(7,3)$. Eventual completion requires the calls to be processed; it is not implied by these safety claims.

  #small[Proof correspondence: docs/examples/RetryPayment.lean, including every-client conservation, remembered keys, and delayed retry rejection. Production treasury conformance and conservation: [PBA].]
]

#study("Protocol study 2 / requirements and construction", "Resource auction: allocate bundles and set prices", id: "auction")[
  *The problem.* Organizations want overlapping bundles of indivisible resources. A bundle can be worth more than its parts. We need an allocation rule and payment rule, not just a highest-bid sort.

  *Requirements.* Allocate no resource twice. Maximize total reported value over the fixed feasible allocations. Make truthful valuation reports a dominant strategy under value-minus-payment utility. Keep truthful participation nonnegative and charge no subsidies. Preserve the settlement ledger. Keep other bidders’ reports private until settlement under the declared sealed-service view.

  #heading(level: 2)[Choose an allocation and charge each bidder’s impact]
  Publish a nonempty finite feasible menu $cal(F)$ and a tie order before collecting reports. Each bidder i submits a valuation table $b_i:cal(F)->QQ$: a rational-valued score for each permitted allocation. In the funded operational version, reports are nonnegative and bounded by public escrow D.

  Store the first authenticated report in i’s private write-once slot. At settlement, compute
  $ a^* (b) in arg max_(a in cal(F)) sum_j b_j (a). $
  For each i, define the best value the others can achieve and i’s charge:
  $ H_i (b_(-i))=max_(a in cal(F)) sum_(j != i)b_j (a), $
  $ p_i (b)=H_i (b_(-i))-sum_(j != i)b_j (a^* (b)). $
  The arg max selects a maximizing allocation; the public tie order picks one if several tie. The charge is the loss in others’ reported value caused by the selected outcome, compared with their best alternative. This is a Clarke-pivot payment. Both maximizations use the same menu.

  Atomically record the allocation and charges, deduct charges from escrow, refund the remainder, and close the instance. Later calls cannot replace the binding reports or repeat settlement.

  #heading(level: 2)[Enforce identity, binding reports, and collection of payment]
  Authentication assigns each report to its bidder; the slot guard enforces one admitted report. The observer’s view omits other bidders’ slots before closing. The modeled settlement delivers the selected resource allocation and applies the specified charges. A physical service must justify these same actions for the economic proof to describe its users.

  The mathematical optimizer is exact over the finite menu. Its existence and correctness do not promise that exhaustive search is fast for a large menu.
]

#study("Protocol study 2 / worked execution", "Auction calculation: a split allocation worth 11")[
  Resources are x and y. A values getting both at 9 and either alone at 0. B values x at 6; C values y at 5. The complete feasible menu allows the split allocation as well as the bundle allocation.
  #table(columns: (1.6fr, 1fr, 1fr, 1fr, 1fr), inset: 8pt, stroke: 0.4pt + rule,
    [Allocation], [A], [B], [C], [Total],
    [Both to A], [9], [0], [0], [9],
    [x to B; y to C], [0], [6], [5], [11],
    [Only x to B], [0], [6], [0], [6],
    [Only y to C], [0], [0], [5], [5])
  The optimizer chooses B and C, with total reported value 11. We now calculate the payments from the same feasible menu.

  *B’s payment.* Ignoring B’s valuation, the best choice gives both resources to A and produces value 9 for the others. In the chosen allocation the others receive value 5, from C. Thus $p_B=9-5=4$.

  *C’s payment.* Ignoring C, the best value is again 9 from A. The chosen allocation gives the others value 6, from B. Thus $p_C=9-6=3$.

  *A’s payment.* Ignoring A, the best value is the split’s 11; the chosen allocation also gives the others 11. Thus $p_A=0$.
  $ (u_A,u_B,u_C)=(0,6-4,5-3)=(0,2,2). $
  With escrow 10 each, bidder balances after settlement are $(10,6,7)$ and the operator receives 7. The total remains $10+6+7+7=30$.

  #heading(level: 2)[Underbidding loses service; overbidding keeps the price]
  If B reports value 2 instead of 6, the split totals $2+5=7$ and A wins. B’s true payoff falls from 2 to 0. If B reports 10, the split still wins and B still pays $9-5=4$: the payment’s benchmark depends on the others, not on B’s winning report.

  These calculations illustrate truthfulness but do not prove it for every valuation table. The next page explains the inequality that covers all reports, including complementary bundle values.
]

#study("Protocol study 2 / proof", "Auction proof: truthful bids maximize true payoff")[
  #heading(level: 2)[The bidder can affect the allocation, not the benchmark]
  Fix i’s true valuation $v_i$ and every other report $b_(-i)$. If the selected outcome is a, i’s payoff under the payment rule is
  $ v_i (a)-p_i = v_i (a)+sum_(j != i)b_j (a)-H_i (b_(-i)). $
  The final term is independent of i’s report. When i reports truthfully, the allocation rule maximizes the first two terms over all $a in cal(F)$. Every outcome selected after a lie is still in that same menu. Therefore the truthful outcome gives at least as much true utility as the lying outcome. This proves dominance against arbitrary other reports.

  #heading(level: 2)[Prove feasible allocation, affordable charges, and conservation]
  Feasibility follows because the maximizer belongs to $cal(F)$. Reported welfare optimality is its defining maximization inequality.

  Let $a_0$ maximize the others’ reported value, so their value there is $H_i$. With $v_i (a_0)>=0$, truthful maximization gives
  $ v_i (a^*)+sum_(j != i)b_j (a^*) >= v_i (a_0)+H_i >= H_i. $
  Subtracting $H_i$ proves truthful utility is nonnegative. Also $H_i$ is at least the others’ value at $a^*$, so $p_i>=0$. For a nonnegative reported table, the same argument bounds $p_i<=b_i (a^*)<=D$, making the charge collectible from escrow D.

  Deducting each $p_i$ from its bidder and adding $sum_i p_i$ to the operator preserves the ledger total. The service’s closed-state guard prevents a second settlement.

  #heading(level: 2)[Equal pre-settlement views preserve hidden-bid privacy]
  Compare runs differing only in outsiders’ hidden bids, with the observing coalition’s inputs and permitted public information equal. Before closing, the service view exposes no outsider bid slot. For the proof, pair the two runs using the same random choices for the observer; this pairing is called a coupling. Equal views give the same action law and retained-memory law; induction preserves equal observation laws until release. Allocation and prices are allowed disclosures at settlement.

  *Where the proof stops.* Coordinated bid changes can lower payments; dominance alone does not establish coalition resistance. Timing, physical delivery, and utility changes must remain within the stated service and economic contracts.

  #small[Proof correspondence: finite-menu optimization and payment inequalities [VCG]; actual sealed execution, private-memory deviations, and pre-settlement observations [ME], Dovetail/Mechanisms/Privacy.lean, and Examples/CombinatorialAuction.lean.]
]

#study("Protocol study 3 / requirements and construction", "Cost sharing: fund service without coordinated gains", id: "costsharing")[
  *The problem.* Several organizations can share a resource costing K. Their identities and service needs are fixed; their values for receiving service are private. We want to choose whom to serve and recover the cost without profitable coordinated reporting.

  *Requirements.* Terminate. Charge served users enough to cover the resource and charge unserved users zero. Do not harm truthful participants relative to opting out. For every fixed list of true values, forbid coordinated changes that leave every member’s expected payoff at least as high and make one strictly higher. Utilities exclude side payments.

  *Execution model.* The service admits authenticated, binding reports, computes the final set, delivers service, and settles collectible charges atomically. The operational instance uses bounded reports and funded escrow. Outsiders’ reports cannot be overwritten; all members of a coalition may coordinate their own reports and private randomness.

  #heading(level: 2)[Remove users who cannot cover their current share]
  Begin with all participants S. If $S != emptyset$, propose equal share $frac(K, |S|)$ to each. Remove every i with reported value $b_i<frac(K, |S|)$. Recompute shares and repeat until nobody is removed. Serve the final set and charge its members the final share. If the set is empty, do not activate the resource and charge nothing.

  For multiple resources with public needs, split each resource’s activation cost equally among its remaining users, then add a participant’s shares. The proof uses the resulting cross-monotonicity rule:
  $ S subset.eq T, i in S => xi_i (T)<=xi_i (S). $
  Here $xi_i (S)$ is i’s charge if S is served. More fellow users cannot increase i’s charge. Equal division of one cost is the simplest instance.

  #heading(level: 2)[A cost of 12 leaves two users paying 6 each]
  Take $K=12$ and reports $(9,8,1)$.
  #table(columns: (1fr, 1fr, 1.4fr), inset: 8pt, stroke: 0.4pt + rule,
    [Remaining set], [Proposed share], [Removal],
    [A, B, C], [$12/3=4$], [C, because $1<4$],
    [A, B], [$12/2=6$], [Nobody: 9 and 8 both cover 6])
  Serve A and B, charging 6 each. Revenue is 12; true utilities are $(3,2,0)$. The algorithm never asks a fairness or truthfulness oracle to choose a set. Its only test compares reports with computed charges.
]

#study("Protocol study 3 / deterministic proof", "Coalition proof: a gain requires someone to lose")[
  #heading(level: 2)[1. Removing users terminates with affordable charges]
  Every changing pass removes at least one participant. No participant is added, so at most n removals occur. At a fixed point, a pass makes no further removals. Each served i then satisfies $xi_i (S)<=b_i$. Under truthful reports this gives utility $v_i-xi_i (S)>=0$. An unserved participant pays zero and gets utility zero.

  #heading(level: 2)[2. Truthful pruning preserves every affordable group]
  Call T affordable at true values when $xi_i (T)<=v_i$ for every $i in T$. If T is contained in a current set S, cross-monotonicity gives
  $ xi_i (S)<=xi_i (T)<=v_i quad (i in T). $
  Thus no member of T is removed by a truthful pruning pass. T survives every pass. The truthful final set $S^*$ is itself affordable and contains every affordable T. This “greatest affordable set” result is the key lemma, proved from the algorithm rather than assumed.

  #heading(level: 2)[3. Any deviation that harms nobody cannot lower charges]
  Let C coordinate new reports, producing served set T; outsiders keep their truthful reports. Assume every coalition member’s true payoff at T is at least its truthful payoff.

  For a served colluder, that payoff is nonnegative because truthful participation is nonnegative. Therefore $v_i-xi_i (T)>=0$, so the colluder can afford its charge at its true value. A served outsider is affordable because its truthful report passed the algorithm’s test. Consequently T is affordable at true values and $T subset.eq S^*$.

  If i is served in T, cross-monotonicity now gives $xi_i (S^*)<=xi_i (T)$, so i cannot pay less than under truthful service. If i is unserved in T, its payoff is zero, which cannot exceed its truthful nonnegative payoff.

  Every coalition member’s attacked payoff is therefore at most its truthful payoff. Together with the assumed no-harm inequalities, all must be equal. No member can strictly gain.

  #small[Proof correspondence: Rule.greatest, individual rationality, and group strategyproofness in [CS]. This page addresses deterministic outcomes; randomized coalitions require the next argument.]
]

#study("Protocol study 3 / randomized proof", "Randomized coalitions: expected gain requires harm")[
  A coalition can use shared randomness and private memory. It might try to rotate who loses across different outcomes, so a deterministic no-gain theorem is not enough by itself.

  Let a random attack produce served set $T_x$ in outcome x. Let p be the distribution of random outcomes x. Let U contain everyone served in at least one positive-probability outcome:
  $ U=union.big_(x in "supp"(p))T_x. $
  U is still a finite participant set. Suppose every coalition member’s expected utility is at least its truthful utility. We show U is affordable at true values.

  #heading(level: 2)[The union of possible served sets must be affordable]
  Suppose $xi_i (U)>v_i$ for some colluder $i in U$. In every outcome where i is served, $T_x subset.eq U$ and cross-monotonicity gives
  $ xi_i (T_x)>=xi_i (U)>v_i. $
  Its payoff is strictly negative whenever served and zero when unserved. Because $i in U$, it is served in at least one positive-probability outcome. Its expected payoff is therefore strictly negative. That contradicts no harm relative to a nonnegative truthful payoff.

  A served outsider can afford its share in that outcome by truthful admission. Its share in the larger set U is no higher, so it too can afford U. Hence U is affordable and, by the greatest-set lemma, $U subset.eq S^*$.

  #heading(level: 2)[Bound each member’s utility, then average over outcomes]
  Every $T_x subset.eq U subset.eq S^*$. As on the preceding page, each member’s payoff in each outcome is bounded above by its truthful payoff. Averaging preserves that inequality. With no harm assumed, every member’s expectation is equal to its truthful payoff; no strict improvement remains.

  The argument allows arbitrary correlation and retained memory because it only uses the actual distribution of served sets and outsiders’ affordable admission. Dovetail connects the protocol’s private-memory coalition executions to these conditions.

  Side payments alter the payoff equation: the worked example in A10 gives a profitable transfer-assisted attack. Fixed true values also matter; this is not an insurance theorem about agreements made before values are learned.

  #small[Proof correspondence: expected_group_strategyproof in [CS], operational coalition bridge [ME], and deployed premise transfer [CSA].]
]

#study("Protocol study 4 / requirements and construction", "Private survey: reveal a noisy answer with a bound", id: "survey")[
  *The problem.* A person has a sensitive Boolean answer b. A collector wants a useful signal without receiving the exact bit. We want correctness with probability $3/4$ and pure differential privacy with $epsilon=ln 3$ for the collector’s complete observed log. Here the protected change is flipping the secret bit, and pure means the additive privacy error δ is zero.

  *Protocol.* Draw a uniform seed $z in {0,1,2,3}$ privately. If $z=0$, send $1-b$; otherwise send b. The collector appends the received bit to its public log. It does not receive z.
  $ Y=cases(1-b & quad "if" z=0, b & quad "if" z in {1,2,3}). $
  As a mathematical client program, this is “sample z; call append(Y); return.” The service stores only the public log. The execution theorem identifies that log’s law with $Y mapsto [Y]$ applied to the response law.

  #heading(level: 2)[Three of four seeds produce the correct answer]
  #table(columns: (1fr, 1fr, 1fr), inset: 9pt, stroke: 0.4pt + rule,
    [Secret b], [Public log [0]], [Public log [1]],
    [0], [$3/4$], [$1/4$],
    [1], [$1/4$], [$3/4$])
  For either input, three of the four seeds report the true bit, proving the accuracy requirement. The log contains exactly one answer, so there are no additional transcript fields to compare in this model.

  #heading(level: 2)[Bound each output probability ratio by 3]
  For each possible output y and either pair of secret bits b, b′,
  $ Pr[Y_b=y]<=3 Pr[Y_(b')=y]. $
  Each probability is either $1/4$ or $3/4$; the largest ratio is 3. Sum this pointwise inequality over any event B. Since $exp(ln 3)=3$, the resulting event inequality is exactly $(ln 3,0)$ differential privacy. For any set of possible logs, take the set of answers producing those logs. Its probabilities obey the same inequality, so the one-element transcript is private too.

  #small[Proof correspondence: Dovetail/Examples/UseCases/RandomizedResponse.lean proves the actual DSL transcript law, exact accuracy, and transcript privacy.]
]

#study("Protocol study 4 / composition and enforcement", "Repeated surveys: compose and enforce the privacy budget")[
  Two independent executions reveal more than one. For secret 1, the probability of logs $([1],[1])$ is $(3/4)^2=9/16$. For secret 0, it is $(1/4)^2=1/16$. The ratio is 9, so this event refutes a $ln 3$ guarantee for the pair.

  #heading(level: 2)[Two releases multiply probability ratios to at most 9]
  For any pair of outputs, multiply the two one-answer likelihood bounds:
  $ Pr[(Y_1,Y_2)_b=(y_1,y_2)] <= 9 Pr[(Y_1,Y_2)_(b')=(y_1,y_2)]. $
  Summing over events proves $(ln 9,0)$ privacy. More generally, adaptive composition checks the next response law for each fixed public history, then uses the actual probabilistic sequencing law. It does not compare only the final response and discard earlier disclosures.

  #heading(level: 2)[A persistent counter limits the number of private answers]
  Dovetail’s private-query service stores a remaining-token count r and the complete public query/reply log. Before each admitted answer it consumes a token:
  $ r>0: quad r'=r-1, quad Y ∼ K_b (q). $
  At $r=0$, it returns a data-independent refusal and logs that refusal. A client can keep calling, but it cannot force another private answer. Instantiate each admitted answer with a kernel satisfying $epsilon$ privacy. The library’s induction on arbitrary client trees proves a total bound $k epsilon$ from k initial tokens, including adaptive queries, refusals, and the client’s returned result.

  #heading(level: 2)[Revealing seeds or resetting the counter breaks the guarantee]
  If the seed z is also public, then Y and z determine b exactly. The extra observation destroys the privacy guarantee. If a restart restores the token count to k, a client can obtain more than k private answers; the accounting induction no longer describes the service.

  The full execution contract therefore needs private fresh sampling, the stated observation boundary, and persistent accounting. These are the operations the proof actually uses, not an assumption that the collector voluntarily stops.

  #small[Proof correspondence: two-release privacy [RR]; arbitrary-client pure-privacy budget and refusal accounting in Dovetail/Protocol/PrivateService.lean; full observation and kernel premises [DPA].]
]

#study("Protocol study 5 / requirements and construction", "Reliable broadcast: agree despite malicious senders", id: "broadcast")[
  *The problem.* One designated sender sends a value to n participants; up to f may behave arbitrarily. The network may delay, reorder, and duplicate messages. Here “deliver v” means the protocol accepts v as its final output, not merely that a network packet arrived.

  *Requirements.* Honest deliveries in the same session must agree. If the sender is honest with a valid input, every honest participant eventually delivers that input. If any honest participant delivers, every honest participant eventually delivers the same value—even when the sender is faulty. This conditional propagation property is called totality. Delivered values must pass the public validity predicate.

  *Assumptions.* The faulty set is fixed for the run, $|F|<=f$, and $n>3f$. Messages have authenticated sender identities and a session identifier. Honest local send/decision slots persist. Progress additionally assumes eventual honest-message delivery and fair honest local processing.

  #heading(level: 2)[Count distinct ECHO and READY senders before advancing]
  INIT is the sender’s proposal; ECHO acknowledges it; READY supports final acceptance. These are message tags, not extra trust assumptions. Each honest participant keeps initially empty ECHO, READY, and delivered slots. It counts distinct authenticated senders in its own inbox. A public validity predicate is a Boolean test of allowed values, such as “this is a well-formed transaction.” Every action below requires it to pass.
  #table(columns: (1.65fr, 1fr), inset: 8pt, stroke: 0.4pt + rule,
    [Trigger], [Action if its slot is empty],
    [A valid INIT(v) from the designated sender], [Multicast ECHO(v)],
    [$n-f$ ECHO(v) senders, or $f+1$ READY(v) senders], [Multicast READY(v)],
    [$2f+1$ READY(v) senders], [Record delivery of v])
  An honest source first multicasts its valid INIT. “Multicast” means the message becomes deliverable to every recipient; individual deliveries are scheduled later. Each slot can be filled at most once. Repeated receipt of an identical message cannot increase a quorum count because the inbox uses distinct authenticated messages and sender identities.

  For $n=4,f=1$, the thresholds are three ECHOs, two READYs to relay, and three READYs to deliver. The two-READY relay rule lets delivery spread after an initial quorum forms. The next pages explain why it cannot create conflicting values from nothing.
]

#study("Protocol study 5 / agreement proof", "Broadcast safety: honest outputs cannot disagree")[
  #heading(level: 2)[1. Large ECHO sets must share an honest sender]
  Any two sets of $n-f$ ECHO senders intersect in at least
  $ (n-f)+(n-f)-n=n-2f>f $
  identities. Since at most f are faulty, an honest participant lies in the intersection. Its ECHO slot is written once, so it cannot authenticate ECHO(v) and ECHO(w) for $v!=w$. Therefore ECHO quorums support at most one value, even across different times and receivers.

  #heading(level: 2)[2. Trace every honest READY back to an ECHO quorum]
  An honest READY(v) is enabled either by an ECHO quorum or by $f+1$ READY(v) senders. In the second case, at least one of those senders is honest and sent READY(v) earlier.

  Follow that earlier honest send. If it also used the relay rule, follow another earlier honest send. The send times strictly decrease, so this chain cannot continue forever. It reaches an honest READY(v) justified by an ECHO quorum. Thus every value in an honest READY slot has an ECHO-quorum origin.

  By step 1 those origins cannot disagree. All honest READY messages in the session therefore have the same value.

  #heading(level: 2)[3. A delivery threshold includes the unique honest value]
  A delivery requires $2f+1$ distinct READY senders, of whom at least $f+1$ are honest. Its value is therefore the unique honest READY value. Apply the same reasoning to a second honest delivery, at any time, to obtain the same value.

  No fairness premise appeared: arbitrary delays may stop delivery, but cannot create a conflicting honest decision. No honest-source premise appeared either: a malicious source can send different INITs, yet the intersection and write-once rules still prevent conflicting delivery.

  *A modeling detail that matters.* Counting three copies of D’s READY is not counting three senders. Replacing the distinct-sender set by an unchecked message count would break the honest-support inference.

  #small[Proof correspondence: authenticated inbox and persistent-slot invariants, ECHO-quorum support, and cross-time agreement in Dovetail/Consensus/ReliableBroadcast/Safety.lean.]
]

#study("Protocol study 5 / progress proof", "Broadcast progress: propagate a value to every honest node")[
  #heading(level: 2)[An honest source causes enough ECHO and READY messages]
  Let the honest source’s valid input be v. Fair local processing starts its INIT multicast. Fair honest-message delivery eventually places it in every honest inbox; fair processing then makes each honest participant ECHO(v).

  There are at least $n-f$ honest participants. Their ECHOs eventually reach every honest receiver, enabling READY(v). All honest participants therefore eventually send READY(v). Since $n>3f$ implies $n-f>=2f+1$, their READYs suffice for every honest participant to deliver v.

  #heading(level: 2)[One honest acceptance makes the relay threshold reachable]
  Suppose some honest participant has delivered v. It saw $2f+1$ READY senders, including at least $f+1$ honest senders. Those honest multicasts eventually reach every other honest participant. The relay threshold $f+1$ is then met everywhere.

  If a participant already has a READY value, the agreement argument says it is v. Otherwise fair processing eventually records READY(v). As above, eventually all honest READYs arrive and the $2f+1$ delivery threshold is met everywhere.

  #heading(level: 2)[Persistent inboxes turn eventual arrivals into a quorum]
  Each message may arrive at a different time. There are only finitely many needed messages, and received messages persist in the inbox. Take the maximum of their arrival times: by that time they are all present together. This finite-collection step is what turns per-message fairness into an actual quorum.

  The same distinction explains the limits. Fairness gives eventual delivery but no deadline. With a faulty silent source, nobody may ever deliver; totality is conditional on a first honest delivery. Persistent slots and session binding are needed for the cross-time argument, including after restarts and across simultaneous protocol instances.

  *What the combined theorem establishes.* Agreement holds under conformance and the fault bound. Totality adds honest delivery and processing fairness. Unconditional delivery of the source’s chosen input additionally requires an honest source with a valid input. The premise packages record these different dependencies.

  #small[Proof correspondence: Liveness.lean, Fairness.lean, and Specification.lean in the broadcast directory [B]; raw-execution premise transfer [BA].]
]

#section("Source map · 1 of 2", "Source map: property definitions and protocol proofs")
References identify production definitions or results inspected for this document. A generic definition is not a certificate that every example satisfies it. A source entry covering multiple modules does not claim a single theorem combines all their guarantees. Paths below are relative to the repository root.

#set text(size: 9.1pt)
#set par(leading: 0.4em, spacing: 0.65em)
*[T] Trace specifications.* Dovetail/Properties/Trace.lean and Dovetail/Temporal.lean. Safety, progress, authentication, agreement, atomicity, replay, finality, accountability, resource bounds, and Byzantine quantification.

*[PV] Privacy definitions.* Dovetail/Properties/Privacy.lean. Perfect and statistical privacy, differential privacy, negligible advantage, computational indistinguishability, and observation-preserving couplings.

*[C] Execution and controllers.* Dovetail/Core.lean, Dovetail/Controllers.lean, Dovetail/ControllerGame.lean, Dovetail/Properties/Protocol.lean, and Dovetail/Protocol/Verification.lean. Execution laws, views, controller memory, coalitions, and property interfaces.

*[I] Invariant lifting.* Dovetail/Protocol/Invariant.lean. Supported-state invariants for arbitrary adaptive terminating service clients; arena invariant lifting also appears in Core and Properties/Protocol.

*[RR] Randomized response.* Dovetail/Examples/UseCases/RandomizedResponse.lean and Dovetail/Examples/RandomizedResponse.lean. Actual client transcript, accuracy, privacy, composition, and disclosure counterexamples.

*[G] Economic definitions.* Dovetail/GameTheory.lean. Nash, dominance, participation, coalition variants, expected-payoff games, and explicitly scoped Bayesian comparisons.

*[B] Reliable broadcast.* Dovetail/Consensus/ReliableBroadcast/Specification.lean, Safety.lean, Liveness.lean, Guarantees.lean, and related modules in the same directory. Cross-time agreement, validity, totality, authenticated provenance, local evidence soundness, and honest logical-transmission bounds.

*[Q] Quorums.* Dovetail/Consensus/Quorum.lean, GeneralQuorum.lean, and Dovetail/Primitives/Emulation.lean. Honest intersection and certificate uniqueness, with explicit signer and scope conditions.

*[TX] Transactions.* Dovetail/Examples/AtomicRPC.lean, TwoPC.lean, and TwoPCTimeout.lean. Concrete transaction and progress/boundary examples.

*[AU] Sealed auction.* Dovetail/Examples/AuctionAccounting.lean, AuctionPrivacy.lean, AuctionDisclosure.lean, AuctionIncentives.lean, and AuctionProtocol.lean. Distinct accounting, confidentiality, disclosure, incentive, and execution results.

*[VCG] Finite-menu allocation and payments.* Dovetail/Mechanisms/Combinatorial/VCG.lean. Exact allocation, feasibility, dominant truthfulness, individual rationality under nonnegativity, nonnegative charges, and a derived ledger accounting identity.

*[OPT] Finite optimization.* Dovetail/Optimization/FiniteMax.lean. A fixed nonempty finite menu, deterministic tie handling, and proved maximization.

*[ME] Mechanism execution bridges.* Dovetail/Mechanisms/Sealed.lean, Equilibrium.lean, and CoalitionResistance.lean. Admission, settlement, payoff transport, and operational deviations with memory.

*[CS] Cost sharing.* Dovetail/Mechanisms/CostSharing/Core.lean, Coalitions.lean, Resources.lean, and Protocol.lean. Served-set selection, payments, correlated coalition resistance, and its qualified economic scope.

*[E] Infinite events and probability.* Dovetail/InfiniteEvents.lean, InfiniteBridge.lean, ExpectedTime.lean, and Consensus/Bitcoin/InfiniteRace.lean. Infinite path laws and qualified eventual-event bounds; the Bitcoin race is an isolated model, not a complete network consensus proof.
#pagebreak()

#section("Source map · 2 of 2", "Source map: assumption packages and primitive semantics")
#set text(size: 9.1pt)
#set par(leading: 0.4em, spacing: 0.63em)
*[PB] Public budgeting.* Dovetail/Institutions/ParticipatoryBudgeting/Model.lean, Allocation.lean, Protocol.lean, Progress.lean, and SearchCost.lean. FJR, feasibility, exhaustiveness, treasury invariants, progress, and modeled search cost.

*[DP] Private selection.* Dovetail/Privacy/PrivateSelection/Weighted.lean, Rational.lean, ExactSampler.lean, Protocol.lean; Dovetail/Protocol/PrivateService.lean; Dovetail/AdaptivePrivacy.lean and ApproximateComposition.lean. Private kernels, exact rational sampling, and adaptive composition.

*[AC] Assumption machinery.* Dovetail/Protocol/Assumptions.lean, AssumptionContracts.lean, and Assurance.lean. Typed premises, conjunction packages, dependencies, consistency witnesses, projection preservation, no rollback, observation boundaries, and response bounds.

*[PBA] Treasury assumptions.* Dovetail/Examples/ParticipatoryBudgetingAssumptions.lean. Distinct raw initial-state and step-conformance premises, generic transfer lemma, and a concrete assurance instance.

*[BA] Broadcast assumptions.* Dovetail/Examples/ReliableBroadcastAssumptions.lean. Conformance, static faults, delivery/processing fairness, and optional honest-valid-source premises.

*[CSA] Economic assumptions.* Dovetail/Examples/SharedInfrastructureAssumptions.lean. Raw admitted-outcome laws, fixed authenticated outsiders, verified allocation conformance, and actual-utility equality.

*[DPA] Private-selection assumptions.* Dovetail/Examples/PrivateSelectionAssumptions.lean. Exact response-kernel equality and complete budgeted-service observation law, as separately registered premises.

*[HA] Protected-register assumptions.* Dovetail/Examples/TheoreticalAssumptions.lean. Independently named code/data integrity, rollback, observation, and responsiveness premises, packages, and a mathematical consistency witness.

*[PR] Generic primitives and emulation.* Dovetail/Primitives/Interface.lean and Emulation.lean. Invocation/interference kernels, explicit leakage/work, feasible contracts, ideal signature provenance, and simulator-based emulation.

*[ST] Atomic claims.* Dovetail/Primitives/AtomicStore.lean. Version-bound advance, stale rejection, monotonicity, duplicate-claim rejection, and a Boolean claim-once transition.

*[HW] Storage primitives.* Dovetail/Primitives/Hardware.lean. Version-store and sealed-snapshot primitive instances, including explicit attack/leakage interfaces and authentic rollback.

*[LANG] Client/service language.* Dovetail/Protocol/Language.lean. Typed calls, finite sampling, stateful interpretation, sequential composition, linking, and disjoint parallel services.

*[PROC] Local processes.* Dovetail/Protocol/Process.lean. Activation trees, private memory, controller compilation, and joint coalition programs.

*[AS] Asynchronous execution.* Dovetail/Protocol/Async/Execution.lean and scheduler adapters in the same directory. Labeled schedules, invariant induction, and weak-fairness progress.

*[CON] Concurrent code.* Dovetail/Protocol/Concurrent.lean and ConcurrentSafety.lean. Tasks, ownership, channels, capability checks, and operational preservation results.

*[REF] Refinement.* Dovetail/Protocol/Refinement.lean. State projections and exact distributional refinement for every client. *[COST]* Dovetail/Protocol/Cost.lean and Dovetail/Resources.lean provide explicit cost semantics.

#v(4pt)
#small[Further orientation: docs/reference/PROPERTY_REFERENCE.md, ASSUMPTIONS.md, DSL_REFERENCE.md, PROTOCOL_CATALOG.md, and docs/ORIGINAL_FORMALIZATION.md. The original note records design intent; the source baseline is authoritative for implemented definitions. The worked studies explain existing results; their numerical calculations are illustrations of those results.]
