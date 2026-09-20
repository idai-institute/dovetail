# Defining and verifying a protocol

Dovetail now checks an agent-authored protocol model, its chosen properties, and a
certificate proving every property on that list. The agent writes both the protocol
and the proofs. Dovetail supplies executable mathematical semantics, reusable proof
rules, and a verification command. It does not generate protocols or proofs itself.

```sh
lake exe cache get
lake build Duper
python3 scripts/dovetail.py check protocols/sealed-auction.json
# For a machine-readable report:
python3 scripts/dovetail.py check protocols/sealed-auction.json --json
```

The command builds the named module, checks that the supplied theorem has the exact
`Verification.Certificate bundle` type, and audits dependencies of both the bundle and
certificate. It rejects `sorryAx`, native decision axioms, and additional logical axioms.
The report records the pinned toolchain, a hash of project Lean sources and dependency
lock, the certified requirement names, and author-supplied assumption descriptions.
A source change during checking invalidates the report. A report verifies the Lean
statements; it does not certify the accuracy of English descriptions or an external deployment.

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
| `Protocol/Language` | Typed calls, finite-support sampling, continuations, persistent service evaluation, linking and exact linked-interpreter agreement |
| `Protocol/Network` | Raw send/receive/malformed actions, runtime permissions, authenticated senders, FIFO state, arena compilation, invariant for all strategies/environments |
| `Protocol/Refinement` | Exact initial and per-call simulation implies all-client-program state/output-law agreement; sequential and disjoint-port composition |
| `Protocol/Game` | Actual program execution produces payoffs; refinement preserves those payoffs and equilibria for every program over the declared interface |
| `Protocol/Cost` | Per-call metering, monotonic accumulated cost, and proof that erasing the meter preserves service behavior |
| `ControllerGame` | Actual private-memory execution games; information-state/controller bijection, every unilateral deviation, and Nash correspondence |
| `Continuous`, `ContinuousBridge` | Infinite measures on general measurable states, complete prefix laws, and exact agreement with finite kernel iteration and `Plant.run` |
| `ContinuousBayesian` | Own-type regular conditioning of utilities integrated over actual infinite runs; almost-everywhere integrability, averaging, Bayesian IC and interim IR contracts |
| `Sequential` | Actual finite continuation kernels, information-set beliefs, fully mixed trembles, Bayes posteriors and sequential rationality/consistency |
| `ApproximatePrivacy`, `AdaptivePrivacy` | Failure-event coupling bounds, dependent-event union bounds, conditional failure bounds, adaptive pure-DP transcript composition and DP transfer with statistical implementation error |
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
Adaptive DP currently composes pure DP directly. Approximate implementation errors have
an explicit transfer bound; this is not the general optimal approximate-DP composition theorem.

## Sealed auction: exact scope

Start with `Dovetail/Examples/SealedAuction.lean`. Its certificate has twelve named
requirements. Supporting code is in `AuctionProtocol`, `AuctionPrivacy`, and
`AuctionIncentives`; the underlying admission/settlement model is in `Auction` and
`AuctionReports`.

The example has four fixed authenticated bidders, one item, and bids/values 0 through 3.
Each bidder has 3 units, so the admitted price is collectible. Two admission opportunities
are followed by one atomic second-price settlement. Ties use the fixed bidder order.
Missing reports mean abstention. Malformed messages are ignored; a first valid report
binds despite retries, changed request IDs, and later aborts.

The checked claims are:

- Total bidder plus seller funds remain 12 for all behavioral executions and all
  arbitrary-memory Byzantine paths, including a coalition containing every bidder.
- Before release, every adaptive coalition has equal observable distributions when its
  own inputs are fixed. The observer includes pooled own inputs/views and all retained
  private memory. The same attack code and enabled service schedule are used in both runs.
- Settlement occurs after three enabled service rounds even against arbitrary coalitions.
  Final settlement is absorbing and admitted bids cannot be rewritten.
- Truthful local code is Nash for actual execution-derived payoffs. Every randomized
  unilateral attacker with arbitrary private memory has expected payoff no greater than
  that code. Honest participation has nonnegative ex-post utility.
- The typed program interpreter agrees with the auction transition execution. Its
  three-call driver has exactly three metered service calls.
- A checked collusion counterexample shows that two bidders can jointly gain. This is
  a certified boundary, not a claim of coalition-proof incentives.

The example also checks that winner/price release can reveal information, and that a
service which never enables a round can stall indefinitely. Privacy is deliberately
limited to times 0, 1 and 2. The service hides admission data before close and settles
atomically by construction. These are ideal substrate assumptions, not cryptographic
implementation or payment-network proofs. They must be realized or replaced for a deployment.

The bound of four bidders and bids 0..3 is material: the report-stage incentive theorem
uses exhaustive kernel checking. Generalizing participant counts or monetary ranges
requires new proofs. The framework itself permits arbitrary finite player counts and
infinite action/state types; this particular certificate does not generalize automatically.
