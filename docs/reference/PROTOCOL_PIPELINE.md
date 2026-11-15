# Defining and verifying a protocol

Dovetail now checks an agent-authored protocol model, its chosen properties, and a
certificate proving every property on that list. The agent writes both the protocol
and the proofs. Dovetail supplies mathematical execution semantics, reusable proof
rules, and a verification command. It does not generate protocols or proofs itself.

```sh
lake exe cache get
lake build Duper
python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only
# For a machine-readable report:
python3 scripts/dovetail.py check protocols/sealed-auction.json --model-only --json
```

The command builds the named module, checks that the supplied theorem has the exact
`Verification.Certificate bundle` type, and audits dependencies of both the bundle and
certificate. It rejects `sorryAx`, native decision axioms, and additional logical axioms.
The report records the pinned toolchain, a hash of project Lean sources and dependency
lock, the certified requirement names, and author-supplied assumption descriptions.
A source change during checking invalidates the report. A report verifies the Lean
statements; it does not certify the accuracy of English descriptions or an external deployment.

`--model-only` checks the certificate without selecting conditional deployment
claims. Domain assumptions are denied by default; select a claim and explicitly
allow its premises or packages to check those claims. For protocol synthesis,
first seal a requester-owned specification, then use `check-request` with its
independently retained digest. A self-declared bundle alone does not establish
that the candidate met an external request. See the
[verification workflow](../audits/VERIFICATION.md#requester-owned-specifications).

## Authoring path

1. **Describe the substrate and fault boundary.** Choose raw action types, rejection
   rules, persistent state, initial distributions, observations, and permitted environments.
   An action type must not require a proof that the sender is honest or authorized.
2. **Define honest code separately.** Use an `Arena.Profile`, arbitrary-memory
   `ControllerProfile`, or typed `Protocol.Program`. A program receives service replies;
   it cannot inspect service state. Untrusted code ranges over the same raw interface.
3. **Fix utilities and information.** `OperationalContext` binds the arena to its
   utility, horizon, prior, outside option, and nonempty environment class. Prove utility
   summability. For continuous types, use the measure backend and regular conditional laws.
4. **List the exact obligations.** Create a nonempty `Verification.Bundle` with unique
   requirement names. Common adapters cover safety, Byzantine paths, active confidentiality,
   incentives, probability, and resources. Other Lean propositions can be included directly.
5. **Prove the obligations.** Supply a theorem of type `Verification.Certificate bundle`.
   A failed property should produce a counterexample or a revised protocol, not a weakened
   property with the same English claim.
6. **Write the manifest and check it.** Copy `protocols/sealed-auction.json`, replacing its
   module, bundle, certificate, and assumptions. Run the command above and the full validator.

Lean is the authoring and specification language. No separate text parser or automatic
natural-language interpretation stands between the reviewed definitions and the checker.
The executable semantics are mathematical distributions: noncomputable PMFs are not a
production runtime, network server, or deployed smart contract.

## Connected reusable components

| Module | What is connected and proved |
|---|---|
| `Protocol/Assumptions`, `Protocol/AssumptionContracts` | Typed packages, allow/ban policies, checked dependency membership and reusable integrity/responsiveness predicates |
| `Protocol/Concurrent`, `ConcurrentSafety` | Dynamic tasks, fresh FIFO capabilities, delegation, joins, iteration, runtime checks and all-schedule freshness |
| `Protocol/Language` | Typed calls, finite-support sampling, continuations, persistent service evaluation, linking and exact linked-interpreter agreement |
| `Protocol/Network` | Raw send/receive/malformed actions, runtime permissions, authenticated senders, FIFO state, arena compilation, invariant for all strategies/environments |
| `Protocol/Refinement` | Exact initial and per-call simulation implies all-client-program state/output-law agreement; sequential and disjoint-port composition |
| `Protocol/Game` | Actual program execution produces payoffs; refinement preserves those payoffs and equilibria for every program over the declared interface |
| `Protocol/Cost` | Per-call metering, monotonic accumulated cost, and proof that erasing the meter preserves service behavior |
| `ControllerGame` | Actual private-memory execution games; information-state/controller bijection, every unilateral deviation, and Nash correspondence |
| `Continuous`, `ContinuousBridge` | Infinite measures on general measurable states, complete prefix laws, and exact agreement with finite kernel iteration and `Plant.run` |
| `ContinuousBayesian` | Own-type regular conditioning of utilities integrated over actual infinite runs; almost-everywhere integrability, averaging, Bayesian IC and interim IR contracts |
| `Sequential` | Actual finite continuation kernels, information-set beliefs, fully mixed trembles, Bayes posteriors and sequential rationality/consistency |
| `ApproximatePrivacy`, `AdaptivePrivacy`, `ApproximateComposition` | Failure-event coupling bounds, dependent-event union bounds, conditional failure bounds, adaptive pure/approximate-DP transcript composition and DP transfer with statistical implementation error |
| `Examples/CASLinearizability` | Operation-history linearizability of every reachable state and prefix of the checked two-operation CAS example, including pending calls |

`Program` is an inductive, terminating interaction tree. Reply domains may be infinite,
so termination alone supplies no uniform call bound. Explicit random draws have finite
support. Controllers provide unbounded repeated interaction and arbitrary private memory. The
network arena schedules one authenticated actor at a time. Other schedulers, hidden
activation, shared resources and resource accounting must be modeled explicitly.
Disjoint-port composition shares neither private state nor implicit credentials.

Refinement covers the declared interface. If a concrete implementation exposes additional
ports, timing, crashes, storage access, or cheaper deviations, its author must represent
those behaviors before transporting incentives or privacy. Per-call costs do not count
all host CPU instructions. A bounded number of calls alone is not a wall-clock deadline.

Sequential equilibrium here is for finite-horizon games with observable decision time;
`PublicTime` is part of the contract. Arbitrary merged information sets spanning distinct
rounds cannot silently acquire a clock. The separate perfect-recall condition is an
application obligation. The library does not claim a general perfect-recall tree compilation
and converse for all arena models. Regular conditional guarantees for continuous types
hold almost everywhere; the chosen posterior at a null type is not a canonical belief.
Adaptive DP composes pure DP and, with finite first-release types, approximate DP with
additive epsilon/delta budgets. Any finite adaptive transcript over a finite alphabet
has the summed budgets. Statistical implementation error has a separate transfer bound.
This does not establish optimal universal approximate-DP composition.

## Sealed auction: exact scope

The default manifest selects `AuctionComplete.certificate` and the typed assurance
record in `AuctionAssurance.lean`. It checks 34 requirements. The original twelve-claim
bundle remains available in `SealedAuction.lean`. See the [complete auction guide](../guides/AUCTION_PIPELINE.md)
for program code, theorem names, the executable demonstration and precise assumptions.

The operational instance has four bidders, bids/values 0..3 and three funded units per
bidder. Its participant programs now execute through the controller and durable-server
interpreters with exact law agreement, including arbitrary-memory deviations. The
symbolic second-price mechanism separately handles arbitrary finite bidder counts and
unbounded natural monetary units, with an explicit affordability premise. A checked
bridge identifies the finite implementation with that mechanism.

Full-lifetime privacy simulates complete coalition transcripts and retained memory using
only own inputs and one public-result query at close. A durable append-only reference
server has materialized-ledger, crash/recovery and all-program refinement proofs. Timed
command traces have bounded-availability deadlines and fee/holding-cost bounds. Permanent
outage, profitable collusion and positive-fee participation failure are checked boundaries.
The demonstration does not implement a filesystem, network or payment adapter.

## Resumable participant programs and realizations

`Protocol/Process` adds private-memory processes whose local trees observe, sample,
emit a typed action or wait. Activation is explicit; inactive processes preserve their
memory. `ProcessGame` relates source execution-derived games to controller games,
including every represented deviation and Nash equivalence. `Protocol/Realization`
projects concrete histories and transports controller/coalition laws and views. This
is an operational program/controller bridge, distinct from a general perfect-recall
extensive-form-tree compiler.

## Structured deployment assurance

Schema `dovetail-verification-v2` retains `module`, `bundle`, `certificate` and descriptive
`assumptions`, and adds an `assurance` declaration. It must have type
`Verification.Assurance bundle`. `Protocol/Assurance` distinguishes external deployment
predicates, established contracts with proofs and conditional arguments with checked
premise names. It requires unique names, no established/external name overlap, and a
witness that the external predicates can hold together. The CLI audits the assurance
record's dependencies and reports metadata decoded directly from normalized Lean
constructors. A precompiled audit executable loads the selected module with persistent
extensions disabled, so target-defined command macros, elaborators, delaborators and
initializers cannot rewrite the audit. It does not trust extensible pretty-printer output
as policy input, and it never promotes an external obligation to a proved fact based on
manifest prose.

Building a Lean source module can execute its macros and commands with the invoking user's
filesystem permissions. The isolated backend protects the logical/reporting pass after
compilation; it is not an operating-system sandbox for arbitrary hostile source code.
The report fingerprint binds the Lean inputs, dependency lock, verifier script and every
protocol manifest; changing any of them makes generated catalog evidence stale.

The auction reports five external platform obligations: authenticated ports, atomic
durable storage, sealed server observations, collectible escrow, and bounded service
windows. Conditional arguments connect actual supplied platform operations to transitions,
port isolation, observations, conservation and physical-time bounds. The model certificate
is proved unconditionally; physical deployment is reported separately as
`external-obligations-remain`. The completeness of the author's modeling choices still
requires review. Existing v1 manifests remain supported.


## Reusing the cross-domain protocol layers

For a sealed mechanism, start with `Dovetail/Mechanisms/Sealed.lean`. A `Sealed n`
record gives private/report/outcome types, a concrete settlement function, utility
computed from the outcome, and recommended messages. The runtime admits one batch,
then settles atomically. Raw submit/abstain/abort/malformed/silence actions all have
semantics. `Setup` supplies the prior, a proved utility bound and a substrate description.

Import `Mechanisms/Privacy` and use `setup.privateBundle` / `privateCertificate` to
include the seven common operational and privacy requirements. Application requirements
remain explicit Lean propositions. `setup.memory_incentive` transports dominant-report
proofs to arbitrary-memory unilateral attacks. `Equilibrium` supplies the weaker Nash
premise; `Supported` handles a declared prior's support. These variants express different
claims and should be chosen intentionally.

`Protocol/Script` evaluates finite deterministic command sequences using the original
interaction-tree interpreter and proves the fold equation. The consensus examples use
it alongside arena invariants. Randomized response uses `Program.sample` directly and
proves the released collector transcript's distribution and differential privacy.
See [all examples and boundaries](../guides/USE_CASES.md).

Every protocol manifest under `protocols/` is checked by full validation. JSON reports
include `requirements` and `requirement_count`, extracted from the reduced Lean bundle;
the text evidence and dependency audit remain available. To add an example, add its
source, explicit umbrella imports, manifest, documentation and appropriate execution or
boundary regressions. Physical realization is not inferred from a verified model.

For long concrete traces, `Protocol/TraceCertificate.Steps` checks each edge against
the actual transition and derives the DSL result. `Protocol/CertificateBuilders` gives
`certify_cons` / `certify_nil` for constructing requirement proofs without simplifying
inside their statements. Named proposition definitions also keep elaboration from
unnecessarily normalizing deeply nested execution projections. They are ordinary Lean
definitions whose full contents remain in the dependency audit.

Consensus authors should distinguish agreement at one state from agreement across
different decision times. `Properties.agreement_of_persistence` combines snapshot
agreement with persistence to prove the original `Properties.Agreement` trace predicate.
`Protocol/CoalitionSafety` exposes supported underlying transitions and finite-run
invariants for private-memory policies. Both consensus examples use these bridges on
actual execution paths; the quorum model matches coalition identities to its fault
configuration, while handover retains non-equivocating guards for every request.


## Packages and concurrent authoring

V3 manifests add `assumption_audit : Verification.AssumptionAudit bundle`; the CLI checks
that it uses the stated assurance and audits all its proofs. Allow/ban flags operate on
typed conditional premises and packages; `--strict-assumptions` rejects legacy manifests.
See [the assumption semantics, commands and current-model audit](ASSUMPTIONS.md).

For dynamic fork/join, fresh channels and loops, use `Protocol/Concurrent`. Its small-step
runtime and arena are separate from the original terminating `Program` interpreter.
[Theory extensions](../theory/THEORY_EXTENSIONS.md) describes constructors, ownership, observations,
adversary scope, generic freshness, completion evidence and remaining refinement limits.
It also documents generalized Groves/quorum proofs, approximate privacy and game dynamics.
