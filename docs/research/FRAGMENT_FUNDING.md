# Fragment funding: complementary workloads with adversarial aliases

Status: implemented protocol, symbolic Lean proofs, executable examples and typed
assumption packages. **Research novelty is unestablished.** This is a candidate
extension of known cost-sharing mechanisms, not a certified resolution of a
previously unsolved problem. The exact theorem and its restrictions are below.

## Problem and relation to existing work

Organizations need overlapping bundles of excludable resources: cached artifacts,
licensed datasets, shared proving inputs, or infrastructure components. Activating
resource r costs c(r) >= 0. A participant values receiving its entire public
workload at v(i), and receives zero value for an incomplete workload. Can a funded
protocol remain truthful when a participant or coalition can replace itself with
arbitrarily many aliases, including aliases that request different fragments of
its workload?

This is an extension of a documented problem, not an established resolution of a
named open conjecture. Penna et al., [Pseudonyms in Cost-Sharing Games (2009)](https://paolopenna.com/papers/renameproof-cost-sharing-TR.pdf),
study identities and cost recovery. Mazorra, [On the optimality of Shapley value
mechanism for funding public excludable goods under Sybil strategies (2024)](https://arxiv.org/html/2312.17058),
Proposition 3.3, already gives the one-resource rule that charges full cost to
a singleton and half cost per user otherwise. We claim no invention of that
rule or of cross-monotone elimination. The candidate contribution is an explicit
composition/aggregation proof for overlapping complementary workloads, partial
delivery, and arbitrary alias populations, connected to an executable protocol.
A search on 21 September 2026 did not establish whether that extension is new.
Other relevant prior work includes Birmpas, Markakis and Schäfer,
[Cost Sharing over Combinatorial Domains](https://arxiv.org/abs/1910.06384),
on strategyproofness, cost recovery and efficiency for multiple services, and
Todo and Yokoo, [Split Manipulations in Cost Sharing of Minimum Cost Spanning
Tree](https://doi.org/10.3233/FAIA200096), on fake-account manipulation in network
cost allocation. Neither combinatorial cost sharing nor split-proofness is a
new research subject. Further literature review and external review are needed
before asserting originality of the theorem proved here.

The existing Dovetail shared-infrastructure protocol assumes fixed identities.
It uses exact equal splitting, which can reward additional identities. The new
protocol deliberately allows surplus revenue to obtain the stronger guarantee.

## Protocol

Publish resource costs and public workload manifests. Each submitted identity
commits to a bundle and a maximum payment, backed by escrow. Start with every
admitted identity. For each resource, charge its sole remaining user the full
cost, or charge each remaining user half its cost when there are at least two.
Sum those charges over each identity's requested resources. Remove every identity
whose bid is below its current charge and repeat until no further removal occurs.
Deliver all requested resources to survivors, charge their escrow, and refund
the rest. The implementation need not identify which aliases share an owner.

The identity/owner map is used only to state and prove the attack theorem. An
owner values the union of resources delivered to its aliases and pays their
aggregate charges. Alias demand must be a subset of that owner's fixed workload.
This is a substantive restriction on the attack class, not a claim that arbitrary
workload reports or arbitrary real-world identities have been authenticated.

## Definitions and proved properties

Let the real owners be `Fin n`, resources `Fin m`, costs `c_r ∈ ℚ≥0`, fixed
public workloads `D_i ⊆ Fin m`, and true values `v_i ∈ ℚ`. The finite protocol
implementation uses nonnegative integer reports bounded by a public escrow
limit; the symbolic mechanism theorems allow rational values and bids.

For a set of active identities `S`, let `N_r(S)` count those requesting `r`.
The price per requesting identity is

\[
q_r(S)=\begin{cases}c_r&N_r(S)=1,\\c_r/2&N_r(S)\ge2.\end{cases}
\qquad p_a(S)=\sum_{r\in F_a}q_r(S).
\]

No payment is collected for an unused resource. The implementation defines the
rate at zero users as `c_r`; this off-allocation value is immaterial to revenue.
Starting at all registered identities, set
`S_(t+1) = {a ∈ S_t | p_a(S_t) ≤ bid_a}` until stable. Prices can only increase
when identities leave. At most `k` passes are needed for `k` identities. Equality
is affordable. The result contains every affordable set of registered identities.

An alias registration has arbitrary size `k`, an ownership map `o : Fin k → Fin n`
and demands `F_a ⊆ D_(o(a))`. Aliases may overlap; their bids need not add up to
the owner's value. For the final served set `T`, define

\[
P_i(T)=\sum_{a\in T:o(a)=i}p_a(T),\qquad
u_i(T)=v_i\mathbf 1[\exists a\in T:o(a)=i\;\land\;
  D_i\subseteq\bigcup_{a\in T:o(a)=i}F_a]-P_i(T).
\]

The existential registration condition matters for empty workloads: a served
owner gets its value once, while a completely absent owner gets zero. Incomplete
delivery receives no gross value and still incurs all its charges.

Write `u_i^H` for the outcome of one truthful full-workload identity per owner.
For any coalition `C`, every outsider retains exactly one full-workload truthful
identity. The coalition may choose any finite number of aliases, ownership,
fragments and bids. The proved deterministic statement is

\[
(\forall i\in C,\ u_i^H\le u_i(T))\ \Longrightarrow\
  (\forall i\in C,\ u_i(T)=u_i^H).
\]

The stronger theorem permits an arbitrary correlated probability mass function
over **the alias count itself**, ownership, fragments and bids. For integrable
owner payoffs at fixed true values, it proves

\[
(\forall i\in C,\ u_i^H\le\mathbb E[u_i(T)])\ \Longrightarrow\
  (\forall i\in C,\ \mathbb E[u_i(T)]=u_i^H).
\]

This is strong Pareto coalition resistance in expected utility, with no side
transfers. It does not assert that an attack cannot help one member while hurting
another. Singleton coalitions give resistance to unilateral false-name attacks.
The term “false-name” in Lean theorem names always has the fragment restriction.

The implementation and certificates establish:

1. Termination within the number of registered identities and the greatest
   affordable served set.
2. No deficit, individually rational truthful participation, escrow conservation,
   and nonnegative payments bounded by each funded bid.
3. No profitable unilateral combination of aliases, fragmentation and misreports.
4. No coordinated alias attack that weakly benefits every coalition member and
   strictly benefits one, including correlated randomized populations, at a fixed
   true value profile, without side transfers.
5. A proof that incomplete paid fragments do not hide a loss from the utility
   definition, and an actual DSL settlement bridge.
6. Checked counterexamples for ordinary equal splitting and for relaxing the
   restriction to fragments of a fixed workload.

The deterministic proof collapses served aliases into complete real workloads.
For a positive-cost resource, an incomplete owner's paid fragments create a
strict loss. If a coalition attack harms nobody, such fragments cannot survive.
If several complete owners use a resource, each owes at most one half-cost share;
if only one does, the total paid by its aliases covers the full resource cost.
This makes every complete collapsed workload affordable at truthful values.
The greatest-affordable-set theorem then excludes a strict coalition gain.

For lotteries, it would be wrong to assume that expected no-harm implies no-harm
in every outcome. Instead take the finite union of real owners who either finish
their workload **or pay a positive amount** in any supported outcome. The proof
shows that a complete owner's aggregate alias charge is at least its price in
this union. If that price exceeds its true value, its utility is nonpositive in
all outcomes and strictly negative in a supported outcome where it is complete
or paying. Its expected utility is therefore negative, contradicting expected
no-harm and truthful individual rationality. The union is affordable; maximality
and cross-monotonicity then give the desired expected-utility bound. Including
paying incomplete owners in the union prevents hiding a subsidy across outcomes.

## DSL and execution bridge

The price rule instantiates the existing sealed service:

```lean
abbrev mechanism (bound : ℕ) := (rule A.resources).mechanism bound
```

The inherited participant `process` submits a sealed bid, then observes the
settlement. The service admits binding messages in the first enabled round and
settles in the second. Silence, abort and malformed messages opt out, including
when the requested service is free. The theorem `actual_dsl_settlement` runs
`Protocol.Processes.run` on the fragment example and proves that its outcome law
is exactly the pure distribution on the computed served set.

The stronger `Aliases.arbitrary_memory_false_name` uses actual
`arena.runCoalition` histories. It lets coalition aliases pool observations,
randomize their messages and keep arbitrary private memory. It proves settlement
and preservation of outsiders' reports, reads the delivered set from the actual
terminal state, and evaluates **real-owner** utility there. It does not use the
sum of fictional alias valuations as the attack payoff. For any fixed finite
registration these payoffs are bounded, so their summability is proved.

The registration is fixed before this operational execution. Randomized creation
of registrations is covered by the separate distribution-level theorem; the DSL
does not dynamically create an unbounded number of participant slots mid-run.

## Worked execution and failures

Resources A and B cost 12 each. Owner 0 wants AB and values it at 18; owners 1
and 2 want A and B respectively and each value their bundle at 7. Truthful service
charges `(12, 6, 6)`, yielding utilities `(6, 1, 1)`. Owner 0 can split into an A
alias and a B alias bidding 9 each. All four identities survive, and the owner's
total charge and utility remain 12 and 6.

If its A alias instead bids zero, that alias is removed; owner 1 then cannot pay
the full 12 for A and is removed too. The B aliases survive. Owner 0 pays 6 for
an incomplete workload and gets utility **−6**, not zero. The compiled demo and
Lean theorem both check this distinction.

Ordinary equal splitting has a separate checked failure: a cost-12 resource,
true values `(12, 3, 3)`, and one owner cloning into two high bidders. Truthful
service charges it 12, while four equal-paying identities charge its two aliases
6 in total. Under the full-or-half rule, the low bidders leave and its two aliases
pay 12 together.

## Boundaries

The protocol allows surplus, may exclude socially valuable workloads, and does
not claim optimal welfare. Three served users of a cost-12 resource pay 18 in
total. True values are fixed before attack randomness; no guarantee is claimed
for commitments made before uncertain values are realized. Malicious withdrawal
may harm outsiders without benefiting the withdrawing party.

Side payments, resale, invented resource demands, physical delivery and a
permissionless cryptographic implementation are outside the positive theorem.
A checked balanced-bribe example lets an otherwise unserved owner subsidize a
resource, receive compensation, and benefit a coalition. This precludes describing
the result as unrestricted transferable-utility coalition resistance.

Subset-only fragments are an attack-domain assumption. Public knowledge of a
workload does not itself make this restriction enforceable against an anonymous
adversary. No attestation or identity-linking protocol is supplied. Applications
with arbitrary self-declared demands cannot inherit this guarantee. Atomic funded
admission/settlement is the existing Dovetail service contract, not a physical
deployment implementation.

Initial executable search found a counterexample to arbitrary invented demands:
three unit-cost resources A, B, C; real workloads AC, ABC, C; true values 9/4,
3/2, 0. Truthful elimination serves AC alone for 2. Replacing AC by aliases AB
and C lets the ABC participant remain; the aliases pay 3/2 together, improving
their owner's utility from 1/4 to 3/4. This witness is checked in Lean alongside
the positive theorem.

## Source map and reproducibility

| File under `Dovetail/` | Role |
| --- | --- |
| `Mechanisms/FragmentFunding/Prices.lean` | Executable prices, cross-monotonicity, no deficit |
| `Mechanisms/FragmentFunding/Aliases.lean` | Physical owner utilities, fragment aggregation |
| `Mechanisms/FragmentFunding/Coalitions.lean` | Deterministic and unilateral resistance |
| `Mechanisms/FragmentFunding/Lotteries.lean` | Random populations and expected coalition theorem |
| `Mechanisms/FragmentFunding/Protocol.lean` | Actual arbitrary-memory controller payoffs |
| `Mechanisms/FragmentFunding/Scenarios.lean` | Positive DSL trace and checked counterexamples |
| `Examples/FragmentFunding.lean` | 24-requirement certificate, including seven inherited sealed-service requirements |
| `Examples/FragmentFundingAssumptions.lean` | Raw deployment subject and four typed assumptions |

The three assumption packages are `fixed-workload-fragments`,
`atomic-fragment-service`, and `complete-workload-no-transfers`. The deployment
claim is `aliases/deployed-expected-Pareto-resistance`. Banning any one of its
four named premises rejects this claim. The representative deployment package
has three real owners and four aliases; the closed symbolic theorem is general.
Its reference witness jointly satisfies the assumptions with a genuinely split
workload. No premise asserts the incentive conclusion.

```sh
python3 scripts/resource_limited_run.py -- lake build fragment-funding-demo
.lake/build/bin/fragment-funding-demo
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/fragment-funding.json --model-only
python3 scripts/resource_limited_run.py -- lake env lean tests/FragmentFundingRegressions.lean
python3 scripts/resource_limited_run.py -- python3 tests/test_fragment_funding.py
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py
```

The Python checks independently implement rational elimination and physical owner
utility, compare compiled examples, exercise 2,000 seeded attacks and 19,000
two-outcome lotteries, and check assumption policies. These finite checks supplement
the symbolic proofs. The normal audit permits only `propext`, `Classical.choice`
and `Quot.sound`; no new logical axioms or proof holes are introduced.
