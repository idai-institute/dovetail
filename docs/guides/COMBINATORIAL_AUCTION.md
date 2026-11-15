# Verified combinatorial resource allocation

This development allocates indivisible resources to participants who value **bundles**.
Examples include a job needing both a CPU reservation and a GPU, or a spectrum bidder
needing several compatible licenses. Splitting resources according to independent
per-item bids can miss these complementarities.

The protocol uses a verified executable optimizer and Clarke-pivot payments. The
mechanism is standard VCG/maximal-in-range design; the contribution here is its
Dovetail formalization, executable solver, operational proof bridges, and checked
failure boundaries. Background: [Roughgarden's VCG and combinatorial-auction
lectures](https://www.timroughgarden.org/f13/f13.html).

```sh
lake exe frontier-demo
python3 scripts/dovetail.py check protocols/combinatorial-auction.json --model-only --strict-assumptions
lake env lean tests/FrontierRegressions.lean
```

## Protocol

1. Publish the resource set, participant identities, feasibility restrictions, allocation
   menu and tie order. The menu is independent of reports and contains a feasible empty
   allocation. Every resource has at most one owner.
2. Each participant privately submits its valuation of every possible bundle. Missing,
   aborted, malformed and abstaining reports mean the all-zero valuation. The first
   admitted report binds. The operational protocol uses values `0..B` and escrow `B`.
3. Enumerate the public menu and select an allocation maximizing reported total value.
   For the full menu, the recursive generator covers every assignment of `m` resources
   to `n` participants or to nobody. Filter this list by the public feasibility predicate.
4. For participant `i`, maximize everyone else's reported welfare over the same menu.
   Charge this maximum minus everyone else's welfare in the chosen allocation.
5. Atomically publish the allocation and payment vector, credit the operator, return
   unused escrow, and close. Later submissions cannot alter settlement.

The charge is an externality payment. It is generally different from both the bid and
an item's independent second-highest bid. Nonnegative revenue means the mechanism has
no deficit; it does **not** mean zero revenue or redistribution to participants.

## What is proved

The mathematical theorems are parameterized by arbitrary finite participant and
resource counts. Rational valuation tables can have unbounded magnitudes and arbitrary
complementarities. Nonnegative values are required for participation and payment upper
bounds; truthfulness itself does not require nonnegativity.

| Property | Scope / theorem |
|---|---|
| Complete executable enumeration | Every resource assignment occurs in `allAssignments`; `enumeration_complete` |
| Correct executable optimization | `Menu.maximize_optimal` proves the scan dominates every menu entry; no maximizing oracle is assumed |
| Public feasibility | `allocation_feasible`, provided the empty allocation satisfies the public predicate |
| No double allocation | `exclusive`, for every assignment, including adversarial reports |
| Global welfare optimum | `allocation_efficient`, against every assignment satisfying the public predicate when using the full menu |
| Dominant truthful bundle reporting | `bundle_truthfulness`, against arbitrary other reports and every alternative valuation table |
| Nonnegative charges / revenue | `no_subsidy`, `nonnegative_revenue` |
| Ex-post individual rationality | `individual_rationality`, for nonnegative values; truthful value covers its charge |
| Derived accounting / payment bounds | `escrow_accounting_identity`, `solvent`; balances sum algebraically and each charge fits escrow. Materialized transfers need a realization proof |
| Actual participant execution | The sealed `Process` and service DSL execution laws identify the admitted reports and settlement |
| Arbitrary-memory unilateral attacks | `arbitrary_memory_incentive`, covering randomized private-memory attacks against truthful other participants in the stated two-round service |
| Secrecy before settlement | The inherited sealed-service coupling covers adaptive coalitions before the public result is released |

The [23-requirement bundle](../../Dovetail/Examples/CombinatorialAuction.lean) includes the
seven common sealed-protocol requirements, symbolic theorems, operational incentives,
and concrete counterexamples. The two enabled rounds are part of the service semantics;
this mechanism does not independently solve Byzantine settlement or physical delivery.

## Concrete instance and failures

There are two resources and three jobs:

- Job 0 values receiving both resources at 10.
- Job 1 values resource 0 at 6.
- Job 2 values resource 1 at 6.

The proved execution allocates one resource each to jobs 1 and 2, achieving welfare 12.
Their payments are 4 each and their utilities are 2 each. The losing job pays zero.
The compiled demo evaluates these same allocation and payment definitions.

Three boundaries have checked witnesses:

- **Coalition manipulation:** jobs 1 and 2 jointly report 20. They retain their resources
  and each pays zero, increasing each true utility to 6. Unilateral DSIC is not
  coalition-proofness, false-name resistance or resistance to side payments.
- **Incorrect optimization:** a greedy allocator gives priority to the largest individual
  job. Keeping exact counterfactual Clarke calculations does not repair it: job 1 can
  raise its report from 6 to 11 and increase utility from 0 to 2.
- **Restricted ranges:** a smaller fixed menu preserves the generic DSIC proof but can
  reduce welfare. The checked restricted menu obtains 10 instead of 12. The generic
  `Menu.approximation` theorem transfers a separately proved coverage guarantee; no
  approximation ratio is asserted for arbitrary restricted menus.

## Assumptions and implementation boundary

The deployed report-stage claim has two independent typed premises:

```sh
python3 scripts/dovetail.py check protocols/combinatorial-auction.json \
  --strict-assumptions --claim allocation/deployed-report-DSIC \
  --allow-package verified-sealed-resource-service \
  --allow-package quasilinear-bundle-values
```

Banning either `implementation/verified-allocation-and-payment` or
`economics/quasilinear-no-externalities` rejects that claim. The raw subject contains
actual settlement and utility functions without correctness proofs. A proved argument
connects these functions to DSIC when the listed conformance predicates hold.
These predicates are not new Lean axioms. The closed certificate's empty external
premise list does not establish physical service conformance.

The reference optimizer enumerates `(n+1)^m` assignments, and a full valuation table
has `2^m` entries per bidder. The implementation is executable and its correctness is
proved; efficient large-instance optimization is still a separate engineering/research
problem. An optimized solver must prove the same maximization contract, or use a
fixed restricted range with explicitly qualified welfare guarantees.

There is no private-budget incentive theorem, fee model, resource-delivery adapter,
cryptographic sealed service, or theorem that exact VCG remains safe under arbitrary
solver approximations. Utilities exclude externalities and use fixed economic identities.

## Source map

- [FiniteMax.lean](../../Dovetail/Optimization/FiniteMax.lean): executable finite menu solver.
- [VCG.lean](../../Dovetail/Mechanisms/Combinatorial/VCG.lean): symbolic payment and incentive proofs.
- [Allocation.lean](../../Dovetail/Mechanisms/Combinatorial/Allocation.lean): resource representation, enumeration, feasibility and bundle reporting.
- [Protocol.lean](../../Dovetail/Mechanisms/Combinatorial/Protocol.lean): sealed admission, bounded escrow and private-memory deviations.
- [Scenarios.lean](../../Dovetail/Mechanisms/Combinatorial/Scenarios.lean): actual outcomes, coalition and solver failures.
- [Assumptions](../../Dovetail/Examples/CombinatorialAuctionAssumptions.lean): deployed utility/conformance policies.


The certificate distinguishes `participation/ex-post-IR` (zero benchmark) from
`participation/actual-abstention` (the actual missing-report outcome). The latter
follows from report dominance, including abstention. `payments/nonnegative-revenue`
is not a claim about operator costs. `payments/escrow-accounting-identity` is an
identity on derived balances; `payments/escrow-solvency` separately bounds the
charges. None establishes a deployed transfer service. The older report labels
`payments/no-deficit` and `payments/escrow-conservation` have been replaced by
these narrower names. The Lean theorem is `nonnegative_revenue`; the superseded
`no_deficit` name has been removed from this mechanism.
