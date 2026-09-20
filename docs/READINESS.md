# Repository readiness assessment

Assessed on 2026-09-20 against [the original design](ORIGINAL_FORMALIZATION.md).

## Verdict

Ready to use as an **agent-assisted protocol modeling and proof workflow**. A protocol,
its substrate and adversaries, execution-derived utilities, a list of requirements, and
proofs can now be assembled into a checked bundle and verified with one command. The
durable auction and thirteen cross-domain examples exercise that path. Protocol and
proof generation remain the agent's responsibility, as requested.

This is an experimental verification library. It is not a deployed auction service or
a proof that a particular network, payment system, or cryptographic implementation
realizes the modeled substrate. The [pipeline guide](PROTOCOL_PIPELINE.md) gives the
exact interfaces and theorem boundaries.

## What the auction establishes

The expanded certificate checks 33 requirements. Independent bidder programs compile to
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
conditional results using actual supplied platform operations. See [the auction guide](AUCTION_PIPELINE.md).

## Cross-domain evidence

The [new use cases](USE_CASES.md) exercise actual protocols across ten economic/game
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
these examples do not establish arbitrary-size mechanism theorems or physical deployments.

## Framework coverage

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
  pure-DP composition and transfer with statistical implementation error are checked.
- The previous semantic repairs, expected-time drift, detection/deposit and Bellman rules
  remain available. Their model-specific premises still require proofs.

## Verification and installation

The full validator builds every library module, audits dependencies of all safe Dovetail
declarations, checks the named catalog, runs both compiled demos, regenerates finite
certificates, compares exploration results, and runs semantic/pipeline regressions. It also builds Duper, audits
its reconstructed proof, discovers and verifies every protocol manifest, and tests CLI
rejection of wrong certificate types, additional axioms and unfinished proofs. See
[VALIDATION.md](../VALIDATION.md) for the resulting counts and local evidence.

Lean 4.19.0, pinned mathlib, Duper and lean-auto are installed on the local ARM64 machine.
The original mathlib and supporting-library revisions were preserved. GitHub Actions is
configured for Ubuntu x86_64; no hosted workflow result has been observed.

## Remaining boundaries

1. **Physical deployment:** the durable Lean reference service and its realization are
   proved. A specific network, authentication/storage adapter, clock and escrow platform
   must discharge the typed external contracts. No cryptographic server replacement or
   physical item delivery is supplied. Generalizing the four-bidder operational fixture
   remains application work; the mechanism theorems already generalize.
2. **Authoring obligations:** review observations and activation, priors, outside options,
   scheduler classes, integrability, costs, and every admitted deviation. A true theorem
   about an underspecified model can still be an inadequate deployment guarantee.
3. **Broader research scope:** no general perfect-recall tree compiler/converse, optimal
   approximate-DP composition theorem, unbounded identity-creation model, automatic
   abstraction algorithm, or universal synthesis/decidability claim is supplied. The
   implemented controller correspondence and finite public-time assessments have their
   stated scope. These limitations do not prevent writing and proving a new protocol.
4. **Release maintenance:** API stability is not promised; the first hosted CI run and a
   reuse-license choice remain release decisions. Kernel enumeration can take minutes;
   portable minimum resource requirements have not been established.

The useful readiness test is now concrete: add a model and its explicit requirements,
write the proofs, and run the bundle checker. The checked auction provides a working
example and a record of both guarantees and failures under a reviewed threat model.
