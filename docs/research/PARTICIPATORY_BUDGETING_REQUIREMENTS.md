# Synthesis challenge: proportional public-budget allocation

Requirements fixed on 2026-09-22, before implementing the candidate protocol.
This is a public-literature-derived challenge, not a commission or endorsement
from an external institution, and not a blind or autonomous synthesis experiment.

## External need

Approval-score budgeting can spend the entire budget on a majority's preferred
projects while leaving other cohesive interests unrepresented. Geographic
partitioning does not solve representation of overlapping or nongeographic groups.
The researchers' [Equal Shares site](https://equalshares.net/) explains this
institutional problem. Peters, Pierczynski and Skowron's
[NeurIPS 2021 paper](https://papers.nips.cc/paper/2021/file/69f8ea31de0c00502b2ae571fbab1f95-Paper.pdf)
formulates Full Justified Representation (Definition 10), proves it attainable,
and reports EJR violations in at least 59 of 366 studied elections. This work
supplies the externally published fairness target; it is not a new open problem.

The task is to construct a finite executable allocation rule and a Dovetail
service protocol that implements it with budget-safe, replay-safe settlement.
The known Greedy Cohesive Rule is an admissible starting point and must be
attributed if used. No algorithmic novelty or efficient city-scale implementation
is required or claimed.

## Fixed mathematical input

There are n > 0 authenticated registered voters and m public projects. Each
project has a nonnegative integer cost c(p), and the common treasury holds an
integer budget B. Each voter submits a nonnegative integer score v(i,p) for each
project. Approval voting is the 0/1 special case. For a project set T, define
C(T) = sum of project costs and u_i(T) = sum of i's scores.

Costs and utilities are exact integers; the development must state this domain
rather than claim a theorem for arbitrary real preferences. Voter identities,
costs, budget and the accepted ballot profile are fixed before allocation.
Registration integrity and honesty of preference reports are different issues.

## Required allocation properties

For the returned set W:

1. Budget feasibility: C(W) <= B.
2. Full Justified Representation (FJR): for every nonempty voter group S,
   project set T and integer beta >= 0, if
   n*C(T) <= |S|*B and every i in S has u_i(T) >= beta, then some i in S
   has u_i(W) >= beta.
3. Exhaustiveness: every omitted project p has C(W union {p}) > B.
4. Termination for arbitrary finite n,m; bounds must distinguish rounds from
   the cost of exhaustive search. No fixed small voter count in the main theorem.
5. Approval specialization: derive Extended Justified Representation for groups
   unanimously approving a proportionally affordable bundle.

FJR is a group-representation guarantee. It is not strategyproofness, immunity
to bribery/Sybil identities, or the cooperative core. Those stronger claims must
not be silently inferred from it.

## Required protocol properties

The protocol operates on a fixed, closed ballot profile through an explicit
atomic durable service. It must compute the selected allocation, permit project
payments, and retain settlement state through retry/restart calls.

- Every finalized allocation meets the three allocation properties above.
- Arbitrary client call sequences cannot authorize an unselected project.
- Each selected project is paid at most once, even with intervening calls/restarts.
- Treasury remainder plus actual project credits always equals B.
- Finalization is stable; later calls cannot replace the accepted allocation.
- A specified honest execution finalizes and pays every selected project in a
  finite explicit call bound. No progress claim under a permanently silent client.
- The universal safety claims apply to every adaptive randomized terminating DSL
  client, not merely a supplied honest script.

No distributed consensus, cryptographic ballot privacy, human eligibility
verification, truthfulness, real bank integration or physical project delivery
is assumed to be proved. Atomic durable state is an explicitly modeled substrate,
not an unregistered conclusion or an arbitrary corruption model.

## Evidence required

Kernel-checked symbolic proofs and dependency audit; a manifest certificate;
executable demonstrations and independent finite checks; a majority-capture
counterexample for a naive rule; and a documented manipulation boundary if one
is found. The finished report must separate the existing allocation literature,
the new formal/service construction, and external review not yet obtained.
