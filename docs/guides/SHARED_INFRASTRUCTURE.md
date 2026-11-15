# Coalition-resistant funding of shared infrastructure

Several organizations need overlapping bundles of shared infrastructure: a compute
cluster, licensed services, network links, or storage facilities. Each resource has a
public activation cost. Each organization's required bundle is public, but its value
for receiving service is private. The problem is to decide whom to serve and recover
the cost without giving a coordinated group a profitable reporting attack.

Dovetail now proves **strong group strategyproofness in expected utility at every fixed
true valuation profile**, including arbitrary correlated, private-memory coalition
controllers. This forbids a deviation that weakly benefits every coalition member and
strictly benefits one. It applies to every coalition size, including the whole population.
For arbitrary coalitions, utilities exclude side payments. For coalitions composed
entirely of participants who would be served truthfully, a stronger theorem permits
balanced internal side payments and still rules out aggregate gains. Another theorem
protects served coalitions against profitable independent provision of their resources.

The mechanism uses the established Moulin cost-sharing construction. This work adds
its executable algorithm, general proofs, operational bridge, and checked boundaries
to Dovetail; it does not claim a new mechanism. For background on cross-monotone cost
sharing and the efficiency tradeoff, see
[Roughgarden and Sundararajan](https://www.timroughgarden.org/papers/trade.pdf).

```sh
lake exe cost-sharing-demo
python3 scripts/dovetail.py check protocols/shared-infrastructure.json --model-only --strict-assumptions
lake env lean tests/CostSharingRegressions.lean
```

## The protocol

1. Publish the fixed participant identities, resource needs, resource activation costs,
   and report bound `B`. Each participant escrows `B` and submits its service value.
   The first admitted report binds; absent, aborted, or malformed submissions opt out.
2. Start with all participants. For each resource, split its cost equally among the
   current participants needing it. A participant's proposed charge is the sum of
   these resource shares.
3. Remove everyone whose reported value is below their proposed charge, then recompute
   shares and repeat. Equality counts as affordable. Lean proves that at most `n`
   removal passes suffice for `n` participants.
4. Serve the surviving participants' complete bundles, charge their final shares, and
   refund unused escrow. Unserved participants pay nothing. Charges are determined by
   the public resource configuration and final served set; the sealed service publishes
   that set atomically and closes.

The implementation uses rational arithmetic. It does not enumerate subsets to choose
the winning group. The termination proof establishes the population-size pass bound;
there is no verified machine-level running-time or rational bit-complexity bound.
Rounding charges to indivisible currency units would need its own proofs.

The symbolic algorithm accepts arbitrary rational reports. The operational instance
uses values `0..B`; opt-out is encoded as `-1`, which cannot afford even a zero-cost
service. The main instance has four organizations, two resources and `B=10`, but the
algorithm and incentive theorems are parameterized by arbitrary finite populations,
resource counts, and operational bounds.

## What coalition resistance means here

Fix a true value profile `v`, a coalition `C`, and an arbitrary joint attack. Let `U_i`
be member `i`'s truthful utility and `E[U'_i]` its actual attack utility, averaged over
the controller's randomness. The central guarantee is:

```
(for every i in C, U_i <= E[U'_i])
    implies
(for every i in C, U_i = E[U'_i]).
```

This is stronger than merely forbidding every member from strictly gaining. An
indifferent accomplice cannot help another member strictly gain while remaining unharmed.
Coalitions can pool their private information, coordinate all their messages, use shared
randomness, and retain arbitrary private memory. Other participants' truthful reports
remain authenticated and outside the coalition's control.

The expectation theorem is proved separately; it is not inferred from deterministic
group strategyproofness. Its key step takes the union of every set served with positive
probability. If a colluder cannot afford its share in that union, cross-monotonicity
makes its utility negative whenever it is served, and zero otherwise. Being served
with positive probability therefore makes its expected utility strictly negative,
contradicting its no-loss condition. Outsiders are affordable by authenticated admission.
Thus the union is affordable at the true values and lies inside the truthful served
set. Cross-monotonicity then bounds every member's attack utility by its truthful utility.

There is also a stronger guarantee for **coalitions contained in the truthful served
set**. Even if some members willingly suffer losses, such a coalition cannot enlarge
the served set: the union of the truthful and attacked sets would itself be affordable.
It can therefore only increase shares or remove service. No participant gains before
transfers, so balanced transfers within the coalition cannot create an aggregate gain.
`served_coalition_resistance` proves this for actual randomized private-memory attacks,
allowing any vector of expected internal transfers summing to zero. The restriction is
substantive: the bribery counterexample recruits a participant who was not served truthfully.

The theorem concerns expectations over an attack **after true values are fixed**. It
does not grant a guarantee for commitments to exchange losses across different future
type realizations, nor, for unrestricted coalitions, monetary compensation between
colluders. Both distinctions have checked counterexamples below.

## Proved properties

The [29-requirement certificate](../../Dovetail/Examples/SharedInfrastructure.lean) combines
seven shared sealed-protocol requirements with twenty-two application requirements.

| Property | Proof scope |
|---|---|
| Algorithm termination and affordability | `eliminate_affordable`, `choose_affordable`: the population-size fuel bound is sufficient; every survivor can afford its final share |
| Greatest affordable group | `greatest`: every affordable set is contained in the computed group |
| Deterministic coalition resistance | `group_strategyproof`: arbitrary rational values, coalitions and coordinated reports |
| Correlated expected-payoff resistance | `expected_group_strategyproof`: arbitrary probability spaces and integrable utilities, at each fixed true profile |
| Transferable reporting resistance for truthful beneficiaries | `served_memory_no_gain`, `served_coalition_resistance`: no aggregate gain under arbitrary attacks and balanced internal transfers when all coalition members would be served truthfully |
| Actual controller executions | `arbitrary_memory_coalitions`: arbitrary coalition sizes, memory types and randomized policies in the sealed arena |
| Unilateral dominance | `strategyproof`, `dominant`: arbitrary other reports, not only truthful opponents |
| Participation | `individually_rational`, `participation`; opted-out participants are excluded even if service is free |
| Exact budget balance | `payment_balance`: total charges equal the activation cost of exactly the resources used |
| Escrow accounting | Nonnegative charges at most `B`; `escrow_accounting_identity` combines derived refunds with payments. Exact cost balance then replaces payments by infrastructure cost; materialized transfers remain a realization obligation |
| Secession resistance | `secession_resistance`: a served coalition cannot increase aggregate utility by providing its resources independently |
| Monotone admission | Raising reports cannot remove previously served participants |
| Standalone affordability | A participant willing to pay its standalone share is served |
| Execution semantics and pre-settlement secrecy | Actual participant programs, service interpreter, binding admission, finality and inherited active-coalition privacy before public settlement |

The general `Rule` requires nonnegative, cross-monotone shares: adding participants
cannot increase an existing participant's share. It does **not** assume truthfulness or
coalition resistance. For the infrastructure application these mathematical premises
are proved from resource counts and public nonnegative costs. Budget balance is also
proved, separately from the incentive theorem.

## Concrete shared-resource example

Resources A and B each cost 6 to activate.

| Organization | Needs | True value | Served | Charge | Utility |
|---|---|---:|---|---:|---:|
| 0 | A | 7 | Yes | 3 | 4 |
| 1 | A and B | 6 | Yes | 6 | 0 |
| 2 | B | 5 | Yes | 3 | 2 |
| 3 | A | 1 | No | 0 | 0 |

Initial proposed charges are `[2,5,3,2]`. Organization 3 is removed. Recomputed charges
for the remaining group are `[3,6,3]`; all three accept, including organization 1 at
zero surplus. Total payments are 12, exactly the resource cost. Lean connects this
result to actual `Process` execution; the native demo evaluates the same definitions.

For any served subcoalition `T`, its current total payment is at most the cost of
activating its resources independently. Since the received bundles are the same,
internal transfers cannot make independent provision a strict aggregate improvement.
The transferable reporting result also covers coalitions contained in the truthful served
set. Neither theorem prohibits bribing otherwise unserved participants to report falsely.

## Checked failure boundaries

- **Side payments:** for one resource costing 6 and values `[6,2,0]`, truthful execution
  serves only participant 0, with utility zero. If participant 2 reports 6, all three
  are served and utilities become `[4,0,-2]`. A transfer of 3 from participant 0 to 2
  gives both conspirators utility 1. The no-transfer theorem correctly rejects the
  original attack because participant 2 loses.
- **Insurance across unknown types:** two equally likely profiles are `[8,2,0]` and
  `[2,8,0]`. Participants 0 and 1 each get expected truthful utility 1. Committing in
  advance to both report 8 gives each expected utility 2, although one suffers a loss
  in each realized profile. This is distinct from attack randomness at a fixed profile.
- **Welfare:** values `[5,2,0]` yield no service, although serving the first two would
  produce net surplus 1. Greatest affordability is not maximum social surplus.
- **Malicious withdrawal:** in the main example, the indifferent organization 1 can
  withdraw, reducing organization 0's utility from 4 to 1 and excluding organization 2.
  The withdrawer gains nothing. Coalition incentives do not imply Byzantine availability.
- **Truncated elimination:** stopping after one pass on values `[6,2,0]` serves the first
  two participants at a charge of 3 each. Participant 1 then gains by abstaining.
  Running elimination to its proved fixed point is necessary.

## Assumptions and deployment contracts

The v3 deployment theorem receives raw correlated outcome laws and utility functions,
with no correctness evidence hidden in their type. It separately requires:

- `admission/fixed-authenticated-outsiders`: a coalition cannot alter outsiders' truthful reports.
- `execution/verified-cost-sharing`: supported outcomes equal complete verified elimination.
- `economics/excludable-value-without-side-transfers`: utilities are exactly service value
  minus the prescribed resource shares, without extra transfers or externalities.

```sh
python3 scripts/dovetail.py check protocols/shared-infrastructure.json \
  --strict-assumptions --claim coalitions/deployed-expected-Pareto-resistance \
  --allow-package authenticated-shared-infrastructure \
  --allow-package excludable-service-no-side-transfers
```

Each premise can be banned independently. A reference subject proves joint consistency.
The conditional argument derives coalition resistance; no premise assumes it. These
predicates introduce no logical axioms. The reference certificate is a proof about the
specified theoretical protocol, not evidence that installed infrastructure, escrow,
authentication, or delivery implements it.

Resource needs, costs and identities are fixed public parameters. Private combinatorial
resource demands, capacity contention, fake identities, resale, free riding on another
organization's access, dynamic enrollment and repeated interaction need additional
models. The service has two enabled rounds; it is not a Byzantine delivery protocol.

## Source map

- [Core.lean](../../Dovetail/Mechanisms/CostSharing/Core.lean): executable elimination, maximality and deterministic incentives.
- [Coalitions.lean](../../Dovetail/Mechanisms/CostSharing/Coalitions.lean): the separate correlated-lottery proof.
- [Resources.lean](../../Dovetail/Mechanisms/CostSharing/Resources.lean): overlapping resource costs, budget balance and secession.
- [CoalitionResistance.lean](../../Dovetail/Mechanisms/CoalitionResistance.lean): reusable report-to-controller incentive bridge.
- [Protocol.lean](../../Dovetail/Mechanisms/CostSharing/Protocol.lean): sealed service, bounded reports, opt-out and funded charges.
- [Scenarios.lean](../../Dovetail/Mechanisms/CostSharing/Scenarios.lean): actual outcomes and failure witnesses.
- [Assumptions](../../Dovetail/Examples/SharedInfrastructureAssumptions.lean): raw deployment laws and policy packages.
- [demos/CostSharingDemo.lean](../../demos/CostSharingDemo.lean), [regressions](../../tests/CostSharingRegressions.lean): compiled reference and semantic checks.
