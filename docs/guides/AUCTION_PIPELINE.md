# Sealed auction: participant code, service implementation and proofs

The default manifest, `protocols/sealed-auction.json`, checks **34 named requirements**
and a structured assurance report. Protocol definitions and proofs are supplied by the
author or agent. Dovetail interprets their programs, checks the proofs and reports the
explicit deployment obligations.

```sh
python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only --json
lake exe auction-demo 3 2 0 0
```

The executable prints winner `0`, price `2`, bidder balances `[1,3,3,3]`, seller balance
`2`, and 12 command slots. Its trace includes a prepared zero bid that crashes before
commit, then successful admission/settlement, then recovery after settlement. The
aborted bid has no effect. This demonstration executes the proved Lean service core;
its durable storage primitive is simulated in memory. It is not a network server,
filesystem adapter or payment integration. Native execution is a smoke test; logical
claims are checked by Lean's kernel, independently of the executable compiler.

## The connected pipeline

The certificate includes `server/materialized-ledger-consistency`: every
replayed log yields the correct balance for each bidder and the seller. This
is a separate obligation from conservation of the total. A wrong-payer change
can preserve the total while violating this per-account requirement.

```mermaid
flowchart TD
  P[Independent bidder programs] --> C[Private-memory controllers]
  C --> R[Durable-server arena]
  R --> A[Abstract auction arena]
  A --> G[Execution-derived utilities]
  A --> V[Full transcript and memory simulation]
  S[Symbolic second-price mechanism] --> G
  T[Timed crash and recovery traces] --> D[Deadline and actual cost bounds]
  B[34-requirement certificate] --> K[Lean kernel and dependency audit]
  E[Typed external platform contracts] --> Q[Conditional deployment arguments]
  Q --> K
```

`Protocol/Process.lean` supplies resumable participant programs. A process has private
memory initialization and a `resume` function. A local interaction tree can:

- observe only the arena's declared local view;
- sample a discrete action/memory law or a finite random choice;
- emit one typed action and save private memory;
- wait, preserving memory and emitting the declared idle action.

The scheduler explicitly decides which processes activate. An inactive process does
not evaluate its tree or change its private memory. Repeated activation permits
unbounded operation; each individual local tree terminates. `PortLocal` and `Inbox`
preserve a service interface's dependent request/reply types. Arena authors still
specify authentication, observation, transport and scheduling semantics. Private data
must not be captured improperly when constructing a program.

The auction's actual bidder program is `AuctionProcesses.bidderProcess`: inspect the
reply; at clock zero submit one's own value; otherwise wait. Each bidder's memory is
separate. `Processes.execution_agreement` proves equality of complete source and
controller execution laws. `compile_surjective`, `compile_update` and
`ProcessGame.nash_iff` cover all represented unilateral deviations. `CoalitionProcess`
also represents every pooled arbitrary-memory policy, including initialization.
These are mathematical semantics; arbitrary PMF kernels are not promised to compile
into runnable machine code.

`Protocol/Realization.lean` transports controller and coalition executions through an
explicit concrete-state/history projection, preserving their observations. The server
instantiates it. `Server.all_participant_programs` connects arbitrary local source
profiles to actual durable-server execution, and `honest_participant_execution`
identifies the complete honest auction law. Extra ports or observable fault behavior
must be included in the contract before applying this theorem.

## General mechanism and the executable fixture

`AuctionMechanism.lean` proves second-price mechanism results for **any finite bidder
count** and **natural-number monetary amounts with no fixed upper bound**. Abstention
is `none`; lowest bidder index resolves ties. Natural units may represent cents or any
other chosen fixed currency precision. Utility is an integer value minus payment.

Symbolic proofs establish winner existence when someone participates, winner
uniqueness, fixed priority, highest-bid allocation, truthful report dominance,
individual rationality, truthful allocation efficiency, second-price revenue,
exact payment balance, affordability and the funded accounting identity.
`exact_payment_balance` equates total modeled debits with the sale price; it does
not cover operator costs. `funded_accounting_identity` requires each admitted bid
to fit its bidder's escrow, so natural-number budget subtraction is exact. These are report-stage
results; arbitrary adaptive opponents are not silently reduced to fixed reports.

The operational fixture still has four bidders, values/bids 0..3, one session, and
three escrow units per bidder. It retains its existing arbitrary-memory unilateral
incentive proof with honest opponents. `AuctionMechanismBridge.lean` proves that its
executable winner/price folds realize the symbolic mechanism. Only this finite bridge
uses enumeration; the new general incentive/accounting theorems do not. Scaling
the durable operational fixture to arbitrary counts remains application work, distinct
from the now-general mechanism theorem.

## Privacy before and after settlement

`AuctionDisclosure.full_lifetime_simulation` proves equality between the real coalition
execution and a simulator's output at **every finite horizon**. The output includes the
whole permitted observation transcript and all retained attacker memory. The simulator
has the coalition's own inputs and attack code. During admission it updates only the
coalition's own local admission and previous-action state.

At close, it makes one permitted query: supply the coalition's binding reports to the
ideal release functionality and receive winner and price. That functionality combines
them with truthful outsiders' reports. The simulator does not receive those outsiders'
values. Subsequent rounds reuse the published result. The statement handles correlation
between the attacker transcript and the released outcome; it is not a naive equality
obtained by conditioning on equal output values.

`Server.full_lifetime_privacy` transfers this simulation to the durable server through
actual coalition execution equality. Privacy is against bidders, including a coalition
of all bidders, under the declared views and service schedule. The trusted server can
read bids. Extra timing, traffic, disk or service-compromise observations require another
model; the deadline theorem alone does not prove privacy of arbitrary physical timing.

## Durable settlement and physical assumptions

`AuctionServer.lean` supplies executable preparation, commit, crash and recovery
operations. A committed append-only log is authoritative; cached snapshots and pending
requests are volatile. Recovery replays the log. A snapshot contains both auction state
and a separately materialized ledger, whose consistency is proved by induction over
committed records. Settlement updates winner debit and seller credit together.

Checked results include conservation of the materialized ledger, no second effect
from a repeated commit, discarded uncommitted work, retained committed work after
crash/recovery, and refinement for every client program over the round interface.
Authenticated delivery updates only the caller's buffer slot. Authentication supplies
the caller identity; a payload cannot select it.

Atomic durable append is a lower-level primitive, not a filesystem implementation.
`AuctionAssurance.Platform` names the operations a deployment must supply: append,
restart, authenticated routing, observable replies, spendable balances and elapsed
time. Its conditional arguments actually use those operations. A mathematical reference
platform proves the obligations are jointly satisfiable. No particular disk, TLS stack,
TEE, bank or physical item-delivery process is certified.

## Availability and costs

`AuctionEnvironment.lean` interprets commands, each consuming one time slot. Before a
successful transaction, a window may contain delays, crashed attempts and discarded
preparations. A successful suffix recovers, prepares the authenticated action batch and
commits it. This models a trusted batching server with explicit bounded delivery and
availability; it does not guarantee censorship resistance on an arbitrary network.

If each of three windows has at most `D` interruption slots, settlement completes within
`3 * (D + 3)` slots, for any bidder actions. If each slot takes at most `T` physical time
units, the bound is `3 * (D + 3) * T`. The deployment argument additionally requires
actual append/restart correctness. Permanent outage is a proved nontermination witness.

Costs are derived from the actual command trace: a submitted prepare attempt incurs a
fee, including an aborted attempt, and reserving three escrow units incurs a holding
cost per slot. These are external utility costs, not undisclosed withdrawals from the
auction ledger. A trace of at most `L` slots costs at most
`(submissionFee + 3 * holdingRate) * L` for nonnegative rates.

`AuctionCosts.approximate_net_incentive` compares actual net payoffs and bounds a
unilateral improvement by the honest execution's cost budget, assuming settlement and
honest outsiders' binding truthful reports. `timed_session_admitted` derives those
reports from the actual first successful batch, despite interrupted attempts. The
certified `timed_net_incentive` compares whole timed session payoffs directly under
truthful outsider submissions and a bounded delivery/recovery schedule.
Exact zero-cost incentives do not imply
exact incentives with these costs. A checked example proves that a losing zero-value
bidder receives net utility `-1` when submitting with a one-unit fee, and `0` when
abstaining. Collusion remains another checked failure of this mechanism.

## Structured assurance and verification

Schema `dovetail-verification-v2` adds an `assurance` Lean declaration to the manifest.
The checker verifies its exact `Verification.Assurance bundle` type, reduces its data
summary, and audits its entire logical dependency closure alongside the bundle and
certificate. The report distinguishes:

- **Established contracts:** exact statements with closed proofs.
- **External obligations:** typed predicates on a deployment, not extra Lean axioms.
- **Conditional arguments:** conclusions proved from only their named external premises.

The API rejects unknown dependency names, overlapping established/external names and
unsatisfiable premise sets without a witness. A report cannot mark a statement proved
without supplying its proof. The auction's five external obligations are authenticated
ports, atomic durable storage, sealed server observations, collectible escrow and bounded
service windows. All remain explicit for a physical deployment.

The model certificate's top-level external dependency list is empty because the model
requirements are mathematical theorems, including conditional deadline/cost results.
The report separately lists the dependencies of the deployment arguments. This does
not mean an installed auction has no trust assumptions. Descriptions and the completeness
of the selected threat model still require review; the checker does not infer semantics
from prose. Schema v1 remains supported for existing bundles.

## Files and validation

The expanded certificate is `AuctionComplete.certificate`; the original twelve-claim
bundle remains available as `Auction.certificate`. The default manifest selects the
expanded certificate and `AuctionAssurance.assurance` (Lean namespace `Auction.Complete`).

`tests/AuctionRegressions.lean` checks large mechanism domains, crash ordering, poisoned
volatile cache, activation/memory semantics, disclosure timing and failed platform
contracts. The compiled demo tests cover ties, zero bids, maximum funded bids and invalid
input. CLI tests reject forged or unfinished certificates and assurance records, wrong
bundle types, malformed manifests, and verify v1 compatibility. Run everything with:

```sh
python3 scripts/validate.py
```

## Accounting names and execution participation

The abstract fixture's wallets are formulas derived from its state.
`Auction.derived_ledger_identity` holds for every abstract state; the all-profile
and coalition-path requirements explicitly call it a derived accounting identity.
The server's materialized-ledger conservation and per-account consistency remain
separate requirements about replayed account updates. Neither discharges an
external payment or storage implementation's conformance obligation.

The complete certificate names `settlement/exact-payment-balance`,
`mechanism/arbitrary-size-funded-accounting-identity`, and
`participation/execution-outside-option`. The last uses the execution context's
actual outside option, zero in this cost-free fixture. A regression raises only
that option to one: participation fails at all-zero values, while arbitrary-memory
unilateral incentive compatibility remains proved.
