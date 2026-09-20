# Repository readiness assessment

Assessed on 2026-09-20 against [the original design](ORIGINAL_FORMALIZATION.md).

## Verdict

Ready to use as an **agent-assisted protocol modeling and proof workflow**. A protocol,
its substrate and adversaries, execution-derived utilities, a list of requirements, and
proofs can now be assembled into a checked bundle and verified with one command. The
sealed-auction example exercises that path. Protocol and proof generation remain the
agent's responsibility, as requested.

This is an experimental verification library. It is not a deployed auction service or
a proof that a particular network, payment system, or cryptographic implementation
realizes the modeled substrate. The [pipeline guide](PROTOCOL_PIPELINE.md) gives the
exact interfaces and theorem boundaries.

## What the auction establishes

The certificate combines pre-release privacy against adaptive coalitions with arbitrary
memory; conservation against arbitrary Byzantine actions; settlement in three enabled
rounds; binding admission and finality; actual-execution unilateral incentives; ex-post
individual rationality; interpreter agreement; and a service-call bound. It also certifies
a profitable collusion witness. Winner and price disclosure after close is intentional.

The model has four bidders and values/bids 0..3. Its report-stage incentive proof is
exhaustive. Those bounds, authenticated fixed identities, sealed binding admission,
collectible atomic settlement, and the enabled service schedule are substantive premises.
Larger auctions, real currency ranges, fees, collusion defenses, dynamic identities,
crashes, cryptographic commitments, or an external settlement layer need their own
models and proofs. Neither the type checker nor the CLI infers them from a manifest.

## Framework coverage

- Typed service programs have stateful probabilistic execution, linking and disjoint-port
  composition. Raw channel operations are checked at runtime and compiled to an arena.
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
declarations, checks the named catalog, regenerates the finite certificates, compares
exploration results, and runs semantic/pipeline regressions. It also builds Duper, audits
its reconstructed proof, verifies the auction manifest and tests real CLI rejection of
wrong certificate types, additional axioms and unfinished proofs. See
[VALIDATION.md](../VALIDATION.md) for the resulting counts and local evidence.

Lean 4.19.0, pinned mathlib, Duper and lean-auto are installed on the local ARM64 machine.
The original mathlib and supporting-library revisions were preserved. GitHub Actions is
configured for Ubuntu x86_64; no hosted workflow result has been observed.

## Remaining boundaries

1. **Deployment realization:** cryptography, parsers, authenticated storage, clocks,
   network behavior, and collectible escrow require implementation/refinement proofs.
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
