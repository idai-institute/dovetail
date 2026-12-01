# Repository readiness assessment

Current validation status updated on 2026-12-01 against
[the original design](../ORIGINAL_FORMALIZATION.md). The domain assessments below
retain their stated mathematical boundaries; the [validation record](../../VALIDATION.md)
identifies exact checked commits, counts and evidence.

## Verdict

The December 1 integration at `077ccf60f` passed all seven configured GitHub
workflows, including core validation, independent participant deployments and
the Ethereum bytecode proof replay. Local validation covered 332 production
modules, an axiom audit of 16,545 safe declarations, 600 exchange tests and both
live demo scenarios. Runtime smoke tests, lint and strict documentation checks
also passed. These are results for that source snapshot, not an assertion that
every later commit has passed. The Rust prototype is retired from normal CI.

The earlier full Ubuntu x86_64 workflow at `9a8f619a5` remains historical evidence
for its own snapshot, including its Rust/WebAssembly checks. Neither snapshot
establishes human semantic approval or physical deployment correctness.

Ready to use as an **agent-assisted protocol modeling and proof workflow**. A protocol,
its substrate and adversaries, execution-derived utilities, a list of requirements, and
proofs can now be assembled into a checked bundle and verified with one command. The
durable auction, thirteen cross-domain examples, concurrent mailbox, protected-register
assumption example, asynchronous reliable broadcast, combinatorial allocation and
budgeted private empirical selection and coalition-resistant shared infrastructure
funding exercise that path. Protocol and
proof generation remain the agent's responsibility, as requested.

This is an experimental verification library. It is not a deployed auction service or
a proof that a particular network, payment system, or cryptographic implementation
realizes the modeled substrate. The [pipeline guide](../reference/PROTOCOL_PIPELINE.md) gives the
exact interfaces and theorem boundaries.

For an introduction, start with the [documentation hub](../README.md),
[checked tutorial](../guides/GETTING_STARTED.md) or [technical PDF](../../presentations/dovetail-introduction.pdf).
The [property reference](../reference/PROPERTY_REFERENCE.md) states the mathematical definitions;
the [protocol catalog](../reference/PROTOCOL_CATALOG.md) lists every certified requirement.

The [multi-unit auction research development](../research/MULTI_UNIT_AUCTIONS.md)
adds counted adaptive real-value queries and a specification of the published
better-than-half DSIC question. That question remains unresolved. The proved
lower bound is restricted to fixed-range optimization; the two-bidder baseline
attains only one-half. These results are not a certified solution of the open problem.

## What the auction establishes

The expanded certificate checks 34 requirements. Independent bidder programs compile to
private-memory controllers and execute against a durable reference server, with exact
history/view distribution agreement. The privacy simulation covers the entire permitted
transcript and retained memory at every finite horizon, allowing one public winner/price
disclosure at close. The ledger is materialized and proved consistent through commit,
crash and replay. Explicit bounded service windows give a timed settlement bound, and
actual traces determine fees and holding costs.

The operational instance still has four bidders and values/bids 0..3. Separate symbolic
mechanism proofs cover arbitrary finite counts and unbounded natural currency; a checked
bridge connects the finite winner/price implementation. Exact incentive/participation
claims retain zero-cost utility. Positive-cost approximate bounds are separate, with a
checked witness that a submission fee can make abstention preferable. Collusion and
permanent outage also remain checked failures.

`lake exe auction-demo` executes the reference core with simulated durable storage and
an interrupted preparation/recovery trace. It is not a network/filesystem/payment adapter.
The typed assurance report records five unresolved physical-platform contracts and proves
conditional results using actual supplied platform operations. See [the auction guide](../guides/AUCTION_PIPELINE.md).

## Cross-domain evidence

The [new use cases](../guides/USE_CASES.md) exercise actual protocols across ten economic/game
models, two quorum protocols and a randomized survey. Their claims distinguish dominant
truthfulness from Nash behavior, prior-supported incentives, coalition failures, funded
conservation and subsidy, welfare objectives, release-time privacy and delivery-dependent
termination. The common execution bridges quantify over arbitrary private-memory attacks; quorum
safety additionally ties each attacking coalition to its configured faulty identities.
Both consensus cases prove the original agreement property across different times,
using persistent decisions and actual supported execution paths.

The exercise found reusable-framework gaps and supplied sealed admission/payoff/coalition
bridges, weaker incentive premises, adaptive privacy before settlement, deterministic DSL
scripts, manifest discovery and structured requirement reports. A committee-switch fork
is repaired with a joint checkpoint. Small finite models remain the main economic fixtures;
their exact operational domains remain explicit. Separate symbolic Groves/Clarke and
parameterized quorum modules now provide broader mechanism and agreement results.

## Asynchronous Byzantine broadcast

The [reliable-broadcast development](../guides/RELIABLE_BROADCAST.md) proves a complete
validated Bracha broadcast contract for arbitrary committee sizes and decidable
payload types. Cross-time agreement, integrity, external validity and finality hold
without fairness. Honest-source validity and faulty-source totality follow from
separate honest-link and local-processing fairness assumptions. Local inboxes,
deduplication and READY amplification are explicit executable operations.

The extension adds labeled asynchronous executions, fair scheduling/finite-collection
rules and a full-history arena adapter, with exact schedule laws and actual-path
projection. A 24-requirement v3 manifest, raw-trace conformance assumptions, compiled
adversarial traces and infinite counterexamples exercise the full pipeline. This is
reliable dissemination under static faults, not total-order consensus or a physical
network implementation. The earlier stateless `Protocol.Network` adapter is unchanged;
new full-history scheduling support is in `Protocol.Async`.

## New protocol and foundation evidence

Reliable broadcast now has local `Process` handlers with exact interpreter refinement,
session projection and fairness transfer, shared union-of-send-log authentication with
session-ID routing, durable crash/restart, and an executable fair scheduler for encodable
unbounded payloads. Generic contracts separate network and processor conformance.
The original full-history arena remains a scheduling model, not an incentive game.

[Combinatorial allocation](../guides/COMBINATORIAL_AUCTION.md) proves executable enumeration and
optimization, public feasibility, full-menu welfare optimality, symbolic bundle DSIC,
IR, no deficit, escrow conservation and operational private-memory incentives. Its
counterexamples distinguish unilateral truthfulness from coalition-proofness and show
why changing the optimizer can break the mechanism. The reference solver is exponential.

[Private selection](../guides/PRIVATE_SELECTION.md) proves sensitivity, exact rational-weight
sampling, event-based DP and empirical accuracy. A new generic privacy service theorem
covers every terminating adaptive randomized DSL client, including the entire public
query/reply/refusal log and client result. Budget consumption is enforced and proved.
A checked ticket-total side-channel demonstrates the limits of output-law privacy.
The reference ticket sampler is exponential and has no constant-time guarantee.

These extend the theoretical verification workflow. Remaining research work includes
adaptive corruption and committee handover within a broadcast instance, optimized
allocation/sampling implementations with refinement proofs, and private-service budgets
that persist safely across restarts or indefinitely many external sessions.

## Coalition-resistant shared infrastructure

[Shared infrastructure funding](../guides/SHARED_INFRASTRUCTURE.md) adds executable cross-monotone
cost sharing for arbitrary finite populations and overlapping resource bundles. The
elimination algorithm computes the greatest affordable group within a population-size
pass bound. Resource prices have proved cross-monotonicity and exact cost recovery.

The positive incentive result is strong Pareto coalition resistance in expected utility:
at every fixed true profile, arbitrary coordinated randomized private-memory controllers
cannot weakly benefit every member and strictly benefit one. It has a separate correlated
lottery proof and a bridge to actual sealed-service execution. Coalitions contained in
the truthful served set additionally resist aggregate reporting gains even with balanced
internal transfers. A served coalition also cannot gain aggregate utility by independently
provisioning its resources, even allowing internal transfers. The certificate checks 29 requirements and three independently
bannable deployment premises.

This addresses coalition resistance for a substantive cost-sharing problem. It does not
turn the earlier auctions into coalition-resistant mechanisms. Explicit counterexamples
cover bribery, ex-ante type insurance, welfare loss, malicious withdrawal and premature
settlement. Public resource needs and costs, fixed authenticated identities, excludable
service and the stated payoff model remain part of the protocol specification.

## Fragmented workloads and alias populations

The [fragment-funding research example](../research/FRAGMENT_FUNDING.md) adds real-owner
payoffs across arbitrary identity populations. An owner values the union of its
delivered fragments once and pays every owned charge, including incomplete delivery.
The executable rule funds all activated resources but can collect surplus. Symbolic
proofs rule out coalition Pareto gains under correlated randomness in alias counts,
ownership, fragments and bids. A separate bridge evaluates arbitrary-memory attacks
on the actual sealed-service execution with a fixed registration.

The critical restriction is that every alias demand is a subset of its owner's fixed
public workload. Outsiders keep one full-workload truthful identity; side transfers
and resale are excluded. Checked attacks show failure with invented demands or bribes.
Four typed deployment predicates expose these conditions and settlement conformance;
none assumes the incentive theorem. Workload attestation, physical delivery and a
permissionless implementation are not supplied. The per-resource price rule is known,
and originality of the composition theorem has not been established. This is a proved
research candidate, not a claim that a recognized open problem has been resolved.

## Public-budget allocation from external requirements

[Participatory budgeting](../research/PARTICIPATORY_BUDGETING.md) starts with published
Full Justified Representation requirements committed before implementation. The
executable approval Residual-Budget Greedy rule, general-score Greedy Cohesive
Rule and completion pass are proved budget-feasible,
FJR and exhaustive for arbitrary finite populations and integer costs/scores.
The dependent-reply service has universal adaptive-client safety, actual credit
conservation, delayed replay rejection and a proved `m+1`-call settlement script.

This is a requirements-to-certified-protocol exercise using published allocation
rules. It is not a novel voting algorithm, an autonomous synthesis evaluation or
an externally reviewed deployment. Approval ballots use polynomial project
search. General scores still enumerate project bundles, but no longer voter
coalitions or numeric score ranges. Eligibility and accepted ballots are fixed inputs, durable atomic treasury operations are the
modeled substrate, and an explicit profitable-reporting witness disproves
strategyproofness. These boundaries are documented and included in the certificate.

## Framework coverage

- Typed assumption packages support allow/ban policies over conditional theorem premises,
  with joint consistency witnesses and recursive logical-axiom checking. Model choices and
  unregistered premises still require review; [the audit](../reference/ASSUMPTIONS.md) records coverage.
- A concurrent small-step DSL supports dynamic tasks, fresh channels, delegation, blocking
  parent joins and iteration. Freshness holds for arbitrary schedules and initial code;
  the example also proves actual arena completion under its specified scheduler.
- Generic finite-outcome Clarke truthfulness, quorum cross-time agreement, potential-based
  Nash convergence and the priced-routing instantiation extend the theory layer.
- Typed service programs have stateful probabilistic execution, linking and disjoint-port
  composition. Resumable local programs have activation, private memory, controller/game
  agreement and complete representation of the declared controller deviation space. Raw channel operations are checked at runtime and compiled to an arena.
- Exact service refinement transports all-interface-program observable laws and actual
  program-game payoffs/equilibria. Private-memory information-state behaviors and controller
  games have a strategy/deviation/Nash correspondence.
- General measurable infinite execution agrees with finite kernel iteration. Continuous
  conditional utilities use regular conditional laws, actual infinite-run payoffs, and
  explicit integrability; guarantees at private types are almost everywhere.
- Finite public-time sequential assessments use actual continuation distributions and
  Bayes posteriors from fully mixed trembles. The two-call CAS example now has an actual
  operation-history linearizability proof, including pending calls.
- Failure couplings, dependent-event union bounds, conditional failure bounds, adaptive
  pure-DP and additive approximate-DP composition and transfer with statistical implementation
  error are checked. Finite adaptive transcripts carry summed privacy budgets.
- The previous semantic repairs, expected-time drift, detection/deposit and Bellman rules
  remain available. Their model-specific premises still require proofs.

## Verification and installation

The full validator builds every library module, audits dependencies of all safe Dovetail
declarations by defining module (including unused private helpers), checks the named catalog, runs all compiled demos, regenerates finite
certificates, compares exploration results, and runs semantic/pipeline regressions. It also builds Duper, audits
its reconstructed proof, discovers and verifies every protocol manifest, and tests CLI
rejection of wrong certificate types, additional axioms, unfinished proofs and
target-defined command/pretty-printer output forgery. See
[VALIDATION.md](../../VALIDATION.md) for the resulting counts and local evidence.

The production library pins Lean 4.34.1, mathlib, Duper and lean-auto. Both local
Linux ARM64 evidence and a completed Ubuntu x86_64 workflow are recorded in
[VALIDATION.md](../../VALIDATION.md). The separate native interpreter extraction
retains its own Lean 4.31 toolchain and historical evidence.

## Remaining boundaries

1. **Model fidelity and policy coverage:** observations, activation, priors, outside options,
   costs, integrability and deviations still need semantic review. The v3 manifests
   have package policy coverage; strict mode rejects legacy metadata. Policies govern
   declared conditional premises, not every choice built into a model.
2. **Scope of new theorems:** concurrent tasks retain fixed economic principals and initial
   code; arena adversaries schedule owned tasks. General freshness is not complete
   noninterference, and liveness still needs progress assumptions. Groves generalization
   covers report-stage mechanisms; unbounded-report operational incentives need suitable
   integrability. General quorum agreement supplies safety, not a complete consensus stack.
3. **Broader research scope:** no general perfect-recall tree compiler/converse, optimal
   universal approximate-DP composition, unbounded economic identity creation, automatic
   abstraction, or universal synthesis/decidability claim is supplied. New concurrent code
   does not automatically inherit every original sequential refinement/cost theorem.
4. **Project maturity:** API stability is not promised. Repository-wide licensing,
   publication clearance and maintainer/release policy remain release work. Full
   hosted validation has passed; retain evidence for each release candidate.
   Kernel enumeration can take minutes;
   portable minimum resource requirements have not been established.
5. **Beyond the current theoretical target:** concrete network, authentication/storage,
   clock, escrow and delivery implementations would need their own realization proofs.
   No physical adapters are required for modeling and proving the theoretical protocol.

The useful readiness test is now concrete: add a model and its explicit requirements,
write the proofs, and run the bundle checker. The checked auction provides a working
example and a record of both guarantees and failures under a reviewed threat model.


## Bitcoin consensus extension

[Bitcoin](../bitcoin/BITCOIN.md) adds a partial executable mainnet-shaped verifier and 65
certified requirements. It proves amount conservation, the rounded subsidy schedule,
a global supply cap, validated most-work selection, delivery-order agreement on
maximum work, and safety of every validating node under arbitrary submissions.
An absorbing IID mining race has proved finite-horizon and infinite-event minority
catch-up bounds and a positive-risk lower bound. Typed contracts keep that probabilistic experiment
separate from the node/network model.

SHA256d, normalized serialization, Merkle mutation detection, witness commitments
and weight are concrete code; the real genesis hash and proof of work are checked
by kernel reduction. Bounded wire decoding, canonical byte-integrity checks, and a byte-level DSL
are implemented and fixture-tested. General transaction/block roundtrips and
encoding injectivity hold under explicit representability and byte limits;
serialized submissions produce exactly the structured node transition.
Core's syntactic UTXO pruning has exact burn-accounting proofs. Script number
conversions have symbolic magnitude/input-limit proofs; SHA-1, RIPEMD-160 and
HASH160 have width proofs and independent runtime vectors. Concrete Script,
legacy/SegWit/Taproot sighashes, ECDSA/Schnorr verification and Taproot execution
budgets are now connected to the actual spent-output context and block-hash flags.
Script execution has fuel-completeness and stack-bound proofs; syntactically pruned
outputs are proved unable to pass the concrete verifier. Independent Core and
cryptographic fixtures cover acceptance/rejection and signature-message bytes.
Full curve-arithmetic refinement, cryptographic authorization security, all-input
C++ correspondence and complete historical consensus fidelity remain unfinished. There is
no network common-prefix/chain-growth/chain-quality theorem, mining incentive
result or Core implementation refinement. These are modeling and proof-development
obligations; Dovetail's logic can express them. Unconditional permanent finality
would be a false target for Bitcoin, as the checked reorganization/race boundaries
illustrate. This extension is ready for theoretical verification and further
formalization, not as a production Bitcoin node.


Local proof work now runs through `scripts/resource_limited_run.py` after
terminal-scope OOM failures during unbounded certificate experiments. The
separate scope limits the whole build tree to 2 GiB with no swap; its failure
isolation has been tested. This is a host reliability measure, not a reduction
in Lean's proof checking. The bounded certificate evaluator reconstructs kernel-checked primality proofs
for both secp256k1 moduli. Group correspondence and cryptographic security remain
open; primality alone does not settle them.
