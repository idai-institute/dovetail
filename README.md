# Dovetail: protocol modeling and verification

**Start here:** [documentation hub](docs/README.md) ·
[checked tutorial](docs/GETTING_STARTED.md) ·
[formalization](docs/FORMALIZATION.md) · [DSL reference](docs/DSL_REFERENCE.md) ·
[property definitions](docs/PROPERTY_REFERENCE.md) ·
[PDF introduction](presentations/dovetail-introduction.pdf).

For complete navigation, see the [production module index](docs/MODULE_INDEX.md)
and [all certified protocol requirements](docs/PROTOCOL_CATALOG.md).

A semantic formalization of observation-based probabilistic protocol games, a property
library, reusable proof rules, twenty protocol/mechanism stress tests, thirteen
additional end-to-end cross-domain examples, a concurrent protocol language, symbolic
asynchronous Byzantine reliable broadcast, verified combinatorial allocation, and
budgeted private empirical selection, and coalition-resistant shared infrastructure, plus a partial Bitcoin consensus
formalization. This revision
includes the framework extensions and repairs from a semantic review against
[the original formalization](docs/ORIGINAL_FORMALIZATION.md).

Define the substrate, protocol, information available to each participant, utilities,
and requirements in Lean; provide proofs; then check the resulting bundle:

```sh
python3 scripts/dovetail.py check protocols/sealed-auction.json
```

The [auction pipeline guide](docs/AUCTION_PIPELINE.md) connects independent bidder
programs, symbolic mechanism proofs, a durable server, disclosure privacy, timed recovery
and costs. The default certificate checks 33 requirements and typed deployment contracts.
The [authoring guide](docs/PROTOCOL_PIPELINE.md) documents the shared API. The agent supplies the protocol and proofs.
Dovetail supplies their semantics, proof rules, and certificate checking. Run the
executable reference service with `lake exe auction-demo 3 2 0 0`; its storage primitive
is simulated in memory, and physical deployment contracts remain explicit.

The [cross-domain guide](docs/USE_CASES.md) covers procurement, public projects,
facility location, bilateral trade, housing, sponsored search, congestion routing,
bandwidth markets, voting, peer prediction, quorum finality, committee handover and
randomized-response surveys. Each has a checked manifest, operational semantics and
explicit failure boundaries. Run `lake exe use-cases-demo` for their reference traces.
The [reliable broadcast guide](docs/RELIABLE_BROADCAST.md) develops an asynchronous
Byzantine dissemination protocol for arbitrary committee sizes and payload types.
Its 24-requirement bundle proves cross-time agreement, honest-source validity,
faulty-source totality, integrity and a quadratic honest-message bound, with explicit
fairness packages and checked failure cases. Run `lake exe reliable-broadcast-demo`.
The [broadcast integration](docs/RELIABLE_BROADCAST.md#local-programs-shared-sessions-and-crashrestart-integration)
adds local participant programs, shared transport/session composition, crash/restart,
and fair scheduling for unbounded encodable payloads.

Two further developments push the framework: [combinatorial resource allocation](docs/COMBINATORIAL_AUCTION.md)
connects a proved executable optimizer to bundle truthfulness, welfare, escrow and actual
private-memory deviations; [private empirical selection](docs/PRIVATE_SELECTION.md)
connects exact rational-weight sampling to accuracy and full-transcript privacy for every
adaptive randomized DSL client, with an enforced budget. Both include checked failures
and typed assumption policies. Run `lake exe frontier-demo`.
The [shared infrastructure protocol](docs/SHARED_INFRASTRUCTURE.md) funds overlapping
resource bundles with exact cost recovery. Its coalition theorem rules out weak gains
for every member and a strict gain for one, even under correlated randomized controllers,
at each fixed true value profile. Coalitions of truthful beneficiaries also resist gains
financed by balanced internal transfers. A separate theorem protects against profitable
independent provision. Side payments and ex-ante insurance have checked failure cases.
Run `lake exe cost-sharing-demo`.

The [fragment-funding research example](docs/research/FRAGMENT_FUNDING.md) extends
cost sharing to arbitrary aliases requesting overlapping fragments of fixed complete
workloads. It proves coalition resistance even with correlated random alias populations
and connects owner payoffs to actual controller executions. Invented demands and
side transfers have checked counterexamples. The per-resource rule is known; novelty
of the composition theorem is unestablished. Run `lake exe fragment-funding-demo`.

The [Bitcoin guide](docs/BITCOIN.md) describes executable UTXO validation, subsidies,
retargeting, cumulative-work fork choice and reorganization, with a global supply
proof for arbitrary delivery schedules. Concrete SHA256d reproduces the genesis hash
in Lean's kernel. Wire decoding feeds a typed byte-level service, with canonical
byte integrity and supply preservation proved. Burn accounting follows syntactic
UTXO pruning. A separate IID mining-race theorem bounds minority catch-up even over
an infinite execution. Concrete Script, ECDSA/Schnorr and legacy/SegWit/Taproot
sighashes are connected to transaction execution and independently fixture-tested.
Full algorithm correspondence, cryptographic authorization security, historical
fidelity and probabilistic network consensus remain incomplete. Run `lake exe bitcoin-demo` for hashing and conflicting-spend
traces, and `python3 tests/test_bitcoin_wire.py` for the Core wire fixtures.

The validator discovers all manifests under `protocols/` automatically.

[Assumption packages](docs/ASSUMPTIONS.md) group typed premises into reusable sets and
let the checker allow or ban them per conditional claim. Nine manifests use this checked
v3 interface: the auction, reliable broadcast, broadcast integration, combinatorial
allocation, private selection, shared infrastructure, fragment funding, Bitcoin and protected register. Legacy models report their policy
coverage explicitly.
The [theory extensions](docs/THEORY_EXTENSIONS.md) add dynamic fork/join and channel allocation,
general finite-outcome Clarke mechanisms, parameterized quorum agreement, adaptive
approximate privacy composition, and a proved convergence example.

The principal distinction is between **a definition of a property**, **a theorem for
proving that property**, and **a proof that a particular protocol satisfies it**.
The presence of a definition does not establish the property for arbitrary protocols.

## Build

On Linux with a systemd user session, use the resource-limited runner for proof
builds, especially on a shared machine:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- python3 -u scripts/validate.py
```

It caps the entire build process tree at 2 GiB RAM, disables swap for that tree,
limits CPU to two cores' worth, and sets Lean's worker count to one. It refuses
to run if the separate systemd scope cannot be created. A build exceeding the
cap can fail; keep expensive certificate experiments separate from normal
validation. See [build resource limits](docs/DEVELOPMENT.md#build-resource-limits).

The project pins Lean **4.19.0** and mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. With [elan](https://github.com/leanprover/elan)
installed, run these commands from this directory:

```sh
lake exe cache get
lake build Duper
lake build
lake env lean Audit.lean
```

[Duper](https://github.com/leanprover-community/duper) is pinned at
`0f56e6f6463c4d8d406de52cc69b29036e4bed7b`, alongside its compatible lean-auto dependency.
It supplies proof-producing automation; mathlib supplies probability, measure theory,
analysis, algebra, finite structures and its tactics. See [setup](docs/DEVELOPMENT.md).

The archive contains source and the dependency lockfile. Lean, mathlib source and
compiled dependencies are downloaded by Lake and are not bundled.

The validation workflow builds the library, checks semantic regressions, and audits every
safe library declaration (including unreferenced private declarations) and regression proof. No unfinished proofs, `sorryAx`, native decision axioms, or
additional logical axioms occur in their dependencies. The allowed standard Lean
axioms are `propext`, `Classical.choice`, and `Quot.sound`. See `VALIDATION.md`.

Start with [the twenty worked examples](docs/STRESS_TESTS.md),
[the five framework extensions](docs/EXTENSIONS.md), or
`Dovetail/Examples/Assurance.lean`. `Dovetail/Core.lean` retains the original arena API.
Import `Dovetail` to use the complete library.

## Added in this integration

1. Stateful primitive contracts and contextual emulation with explicit simulator order.
2. Strong-linearization interfaces over concrete execution prefixes and progress-aware clocks.
3. Measure-valued finite dynamics, a non-atomic prior, and finite/infinite PMF semantic bridges.
4. Finite-code resource-bounded adversaries, including stateful oracle interaction.
5. Principal/identity ownership, explicit weak/full implementation, and coalition-refinement errors.

The twenty topics include blockchain, HTTPS handshakes and replay, TEE rollback,
auctions, coordination, concurrency, CRDTs, secret sharing and differential privacy.
Positive proofs and counterexamples are both first-class results. The [coverage catalog](stress/coverage.json)
lists named proofs and model assumptions; [STRESS_TESTS.md](docs/STRESS_TESTS.md) walks through
requirements, representation, proof method and limits for every example.

Eight finite transition certificates are checked against actual Lean successor functions,
not imported safety flags. Five unsafe variants have checked bad execution prefixes.
Finite strategic certificates use `decide +kernel` where necessary; this is kernel
reduction, not `native_decide`. Generic proof rules and algebraic proofs complement
these bounded models.

Additional reproducibility commands:

```sh
node stress/suite.js
python3 stress/generate_certificates.py
python3 scripts/validate.py
```

The JavaScript exploration is supplementary. Building the supplied Lean source requires
neither JavaScript nor certificate regeneration.

See [Development and reproducibility](docs/DEVELOPMENT.md) for prerequisites,
script side effects, generated-file maintenance, and checksum updates.
See [Readiness assessment](docs/READINESS.md) for the current verification and gaps.

## Core semantics

`Arena n` contains states, events, per-player action/type/view types, environment
actions and observations, a normalized initial distribution and transition kernel.
Actions have state-independent types. The transition law must reject invalid actions;
it must describe the substrate's capabilities, not assume honest behavior.

```lean
-- Within namespace Dovetail.Arena, for A : Arena n:
abbrev Strategy (i : Fin n) :=
  A.PrivateType i → A.View i → PMF (A.Action i)

-- Canonical finite execution law:
-- A.run θ σ η t : PMF A.Hist
```

Player strategies receive only their own type and declared view. The environment also
has a view-based strategy. Independent joint action sampling is defined recursively in
`independent`; current action choices do not observe each other. Shared signals belong
in state and views. `nextCoalition` additionally supports pooled observations and a
correlated joint action distribution for a coalition. `Controllers.lean` adds explicit
private memory, physical activation opportunities, and iterated coalition execution.
`ActiveConfidentiality` quantifies over adversarial coalition code and retained memory.
`StatefulByzantineCorrect` supplies the corresponding universal-path correctness contract.
Use transcript-valued views when the observer retains its observation history.

`History` records the initial state and every round's environment action, joint action,
emitted events and resulting state. `run` constructs finite laws by PMF bind and map.
`Probability.infiniteLaw` constructs the infinite measure using mathlib's
Ionescu–Tulcea theorem; it is not an assumed execution-measure field. The construction
requires countable histories, equipped with the discrete sigma algebra, and proves
normalization. `InfiniteBridge.lean` now proves unconditional finite-prefix consistency
and exact agreement of every infinite time marginal with the original finite `Arena.run`.
`Coupling.lean` separately derives infinite law equality from equality of all finite
observation prefixes; equality of individual time marginals alone is insufficient.

`Arena.Executions` describes all support-compatible infinite paths. These include
individual paths of probability zero. Universal path termination and almost-sure
termination therefore remain distinct. The leader-election example proves exact finite
failure probabilities and almost-sure termination in the constructed infinite measure.
`KernelArena.lean` additionally provides a normalized measure-valued finite-horizon backend
and a continuous unit-interval prior, with a proved PMF-bind embedding.
`ContinuousBridge` proves that the general infinite law has exactly the finite kernel
marginals. `ContinuousBayesian` constructs own-type conditional utilities from actual
infinite executions, with almost-everywhere integrability and an averaging theorem.

`ChannelSystem` defines heterogeneous FIFO queues, send/receive operations and an
authorized-action interface. `MachineState` factors local state, queues, shared objects,
clock and resources. `Protocol/Network` executes raw channel actions with runtime
permissions and compiles them to an arena. `Protocol/Concurrent` adds dynamic tasks, fresh channel capabilities, explicit delegation,
parent-only joins and potentially unbounded iteration, with a checked freshness invariant.
See [its execution and adversary scope](docs/THEORY_EXTENSIONS.md).
`Protocol/Language` supplies typed service interaction programs,
stateful interpretation, linking, and disjoint-port composition with proved law agreement.
`Protocol/Refinement`, `Protocol/Game`, and `Protocol/Cost` connect service simulation,
actual program payoffs, every interface deviation, and call metering. Lean is the authoring
language; there is no external DSL parser or production-code extractor.
`Resources.lean` and `Interactive.lean` do provide an
executable finite-code bit-tape language for resource-bounded adversaries, including
protected state across oracle calls. `OneShot` embeds simultaneous mechanisms in arenas;
`ExplicitMachine` embeds the finite transition examples.

## Property coverage

Unless a proof is named, the entry below is a **specification definition**.

| Property | Lean definition / proof support |
|---|---|
| Safety | `Properties.Safety`; `Arena.run_invariant`, `Arena.invariant_all_paths`, `Temporal.invariant` |
| Liveness and termination | `Liveness`, `Termination`, `LeadsTo`, `Until`; `rank_termination` |
| Agreement and eventual consistency | `Agreement`, `EventualConsistency` |
| Byzantine resistance | `ByzantineResistance`, `Arena.ByzantineCorrect`; downward closure |
| Availability, request fairness, censorship | `Availability`, `RequestFairness`, `CensorshipResistance` |
| Scheduler fairness | `WeakFairness`, `StrongFairness` |
| Authentication | `Authentication`, `InjectiveAuthentication`; injective implies ordinary correspondence |
| Non-repudiation | `NonRepudiation`: evidence soundness **and** eventual evidence availability |
| Accountability | `Accountability`; explicit `CounterfactualAccountability` interface for a chosen causal semantics |
| Equivocation | `EquivocationResistance`, `EquivocationDetection` |
| Fork consistency | `ForkConsistent`, `NoJoin` with legal, locally extending client views |
| Linearizability | `Linearizable`, with legal completions, input/output legality and real-time order |
| Serializability | `Serializable`, relative to a specified observational equivalence |
| Atomicity | `Atomicity`, separately `TransactionResolution` and `ExclusiveResolution` |
| Idempotence and replay | `Idempotence`, `ReplayResistance` (unique effect per key) |
| Freshness, monotonicity, finality | `Freshness`, `Monotonicity`, `Finality` |
| Resources, time, complexity | `ResourceBound`, `TimeBound`, `ComplexityBound`, `ExpectedCostAtMost` |
| Probability specifications | `AlmostSure`, `ProbabilityAtLeast`; measurability is explicit |
| Incentive compatibility | `Nash`, `EpsilonNash`, `Dominant`, `DominantProfile`; dominance implies Nash |
| Bayesian / ex-post IC | `BayesianIC`, `ExPostIC`; a supported-type posterior is constructed by `Probability.posterior` |
| Individual rationality | `IndividuallyRational`, `InterimIR`; `nash_ir` requires a valid outside-option deviation |
| Coalition resistance | All-strict, Pareto, per-member and transferable definitions; independent profiles and general coalition models distinguished |
| Rational plus Byzantine | `KTResilient`, indexed by explicit Byzantine behaviors |
| Subgame perfection and sequential equilibrium | `SubgamePerfect`; `FiniteExtensive.Assessment.SequentialEquilibrium` with actual continuations, public decision time and trembling Bayes beliefs |
| Welfare and implementation | `Welfare`, `Efficient`, `WeakImplementation`, `FullImplementation` |
| Budget constraints | `BudgetBalanced`, `NoDeficit` |
| Confidentiality | `PerfectPrivacy`, `StatisticalPrivacy`, `Arena.FiniteConfidentiality`; observation-preserving coupling theorem |
| Differential privacy | `DifferentialPrivacy`; adaptive pure-DP composition and transfer with explicit statistical implementation error |
| Computational privacy | `ComputationalIndistinguishable`, `Negligible`; executable resource-bounded machine classes and stateful distinguishing experiments are supplied |
| Deniability | `Deniability`, `DeniableAs`: possible alternative executions, not a probabilistic/coercion-security theorem |

Most traditional definitions live in `Dovetail.Properties`. Equilibrium definitions
live in `Dovetail.StrategicGame`, `Dovetail.BayesianGame`, or `Dovetail.CoalitionModel`.

Agreement can be a single-trace property when global state includes every replica.
Accountability needs a stronger hyperproperty only when its chosen meaning involves
counterfactual executions. The definitions do not force all these notions into one
temporal logic: Lean propositions provide the common specification layer.

## Reusable proof rules

- **Inductive invariants:** initialization plus preservation yields safety for every
  finite execution support and every support-compatible infinite path, for arbitrary
  player and environment strategies.
- **Ranking:** a natural-number rank decreasing at every nonterminal transition yields
  a transition bound. A scheduler allowed to stutter needs a separate progress argument.
- **Bellman certificate:** local upper-bound inequalities imply a payoff upper bound
  for every randomized policy in a finite decision problem. This can be used to bound
  deviations after fixing the other players' strategies. `BestResponseCertificate` and
  `best_response_equilibrium` require an explicit representation and payoff bound for
  every deviation; automatic compilation from arbitrary arenas is not implemented.
- **Equilibrium implications:** dominant strategies imply Nash; Nash plus an available
  outside-option deviation implies individual rationality; per-member coalition bounds
  imply transferable and Pareto coalition resistance.
- **Privacy coupling:** a joint distribution with the required marginals and equal
  observations on its support establishes equality of observable distributions. Step
  couplings iterate over actual controller executions; full prefix equality determines
  an infinite observation law.
- **Strategic refinement:** if every concrete deviation has an abstract representative,
  an abstract epsilon-equilibrium transfers with error `ε + δD + δH`. The two errors
  control deviating and honest utilities separately.

`Probability.expectation` requires a summability proof. `IntegrableUtility` and
`ExpectedCostAtMost` require integrability. This prevents a divergent sum or integral's
default Lean value from being accepted as a meaningful expected utility.

The repaired contracts and API migrations are described in
[the semantic review](docs/SEMANTIC_REVIEW.md). `BayesianIC` and `InterimIR` now use
prior-conditioned actual payoffs. `OperationalContext` binds the environment class,
utility, horizon, prior and outside options. History timestamps denote unique event
positions. Agreement is cross-time; atomicity and accountability include resolution
and publication conditions respectively.

`ExpectedTime.lean` proves a tail-sum identity for first completion and an integrated
drift bound, including measure-zero nontermination. `Enforcement.lean` proves the
explicit detection/deposit inequality under bounds on gross benefit and expected penalty.
`Examples/Auction.lean` provides a multi-round ideal auction in addition to the original
reporting game; `HTTPSCorrespondence.lean` supplies chronological authentication events.

## Four-player assurance example

Players A–D each have 10, each value project activation at 16, and the project costs 40.
Players are invited in fixed order. A pledge binds its 10 in escrow. Decline or timeout
refunds all pledges. The fourth pledge atomically pays 40 and activates the project.

`State.open k` means exactly the first `k` players have pledged; the wallet/escrow
balances are derived from this compressed ledger state. `State.funded` and
`State.aborted` are absorbing. This is an abstract authenticated escrow primitive;
conservation is proved for its representation and transitions, not for an external
ledger implementation.

The checked theorem statements cover:

- Conservation of the 40 units for arbitrary behavioral strategies and timeout policies.
- Atomic settlement, complete refunds on abort, and absorbing final outcomes.
- Termination within four decision rounds under the specified transition relation.
- Agreement between pure-strategy payoffs and the actual four-round state execution.
- Equality of the honest four-round arena state distribution with the point mass at
  the funded state (`honest_funding_law`), via the deterministic-execution bridge.
- Honest payoff 6, Nash equilibrium, and individual rationality.
- No profitable transferable coalition; an additional upper bound covers **every PMF
  of ledger states**, including correlated randomized outcomes and more distributions
  than feasible coalition strategies can generate.
- All-decline is a Nash equilibrium but is not subgame perfect.
- In the reduced pure-strategy extensive form, a profile is subgame perfect exactly
  when everyone pledges; consequently every such equilibrium funds the project.

The SPE theorem covers the four meaningful decision subgames, including off-path
subgames. Earlier players have dummy continuation actions. This is a perfect-information
example; `Sequential.lean` separately supplies belief-based sequential rationality and trembling
consistency over actual finite continuation laws for games with observable decision time.
Perfect-recall embeddings remain explicit application obligations.
The SPE proof is for reduced pure strategies. The randomized coalition payoff bound
does not by itself constitute a randomized SPE uniqueness theorem.

A decision round includes execution of the active player's choice or a timeout.
The four-round theorem is not an unconditional wall-clock theorem in an asynchronous
network. Activation cannot be forced against a malicious holdout, although termination
and refund can still be required. Costs, side payments, external benefits, new identities,
and compromised escrow would change the game and require new proofs.

## What is still an implementation obligation

This project supplies a checked semantic foundation, not an automated synthesis engine.
Duper provides proof-producing automation. The project does not contain an extraction
pipeline, a verified abstraction algorithm, or general decidability claims. The observer projections, outside options, priors,
subgame restrictions, legal-history specifications and adversary classes supplied by a
user remain part of the specification to review.

Cryptographic primitives, parsers, authenticated storage, clocks and escrow are not
derived from plain typed channels. Their physical/software realization needs separate
refinement and security proofs. The suite includes ideal primitive interfaces,
resource-bounded adversaries, a Sybil game, contextual emulation proof rules and
geometric almost-sure termination. Integrated expected-drift rules, continuous Bayesian
conditioning, finite belief-based sequential-equilibrium contracts, failure coupling and adaptive pure-DP composition are
now supplied. Unbounded identity-creation models, general perfect-recall compilation,
optimal approximate-DP composition and full TLS/consensus/hardware realization remain
outside the implemented scope. The precise boundaries
and theorem names are listed in the two linked guides.

The infinite path construction uses the standard mathlib theorem
[`Kernel.traj`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean).
All external mathematics is supplied through the pinned mathlib dependency.
