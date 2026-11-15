# Concurrent protocols and broader theory

The target is a theoretical protocol with precise behavior, adversaries and properties.
Protocol authors still supply the design and proofs. These additions extend what can be
expressed and reuse existing execution/property infrastructure.

## Concurrent DSL

`Protocol/Concurrent.lean` adds a small-step language alongside the existing terminating
`Program` and resumable `Process` languages. `Code I Message Value` supports:

| Constructor | Meaning |
|---|---|
| `done`, `call`, `random` | Return a value, invoke a typed service, or draw from a finite-support PMF |
| `yield` | Advance the local program by an explicitly scheduled step |
| `spawn` | Allocate a fresh child task; return its identifier to the parent |
| `join` | A parent waits for its child and receives its result; unauthorized joins return `none` |
| `newChannel` | Allocate a fresh FIFO channel and give its creator a capability |
| `grant` | Delegate a channel capability to an allocated task |
| `send`, `receive` | Capability-checked enqueue/dequeue; empty or unauthorized receives return `none` |
| `iterate` | Execute a body, test its returned value and repeat or continue; no termination requirement |

`Code.bind` sequences parent computations. Children inherit the parent's principal and
current capabilities; capabilities granted later are explicit. Names are natural numbers
and can be guessed, so authorization is checked separately. Capabilities permit sending,
receiving and delegation. Joins are parent-only and completed results persist; repeated
joins can read the same result. Channels and task identifiers are never reused.

`execute` consumes a schedule in chronological order. `principalStep` permits a principal
to schedule only its own tasks. The compiled `Arena` has fixed economic principals,
unbounded task creation, and an environment selecting which principal acts. The task
allocation counter is public; each principal sees only its own completed results.
The environment sees task/channel allocation counts. An arena adversary controls
scheduling of its fixed code; specifying malicious code is a separate modeling choice.

`ConcurrentSafety` proves freshness for every finite schedule, including probabilistic
calls and draws, and an invariant for every arena profile and environment. Runtime checks
reject unauthorized send, receive and scheduling. The checked mailbox example allocates
a channel, forks a sender, joins it and consumes its message. It proves both the scheduled
execution and actual seven-round honest `Arena.run` completion. Other checks cover a
blocked join, iteration, guessed-channel rejection, successful delegation and unrelated
join rejection.

```sh
python3 scripts/dovetail.py check protocols/concurrent-mailbox.json
```

Every task can issue calls in the supplied service interface. Channel capabilities do
not authenticate those service calls. A protocol needing per-principal service access
must model the credentials/authorization in that interface and service, or prove the
required restriction on its task programs.

Message and result types are shared within one runtime; sum types encode variants.
Receiving is nonblocking; waiting for a message can be written with iteration. There is
no automatic fairness, cancellation, capability revocation, metadata privacy or termination
claim. Freshness is a safety invariant, not a complete capability noninterference theorem.
`Code.ofProgram` embeds the sequential syntax, but a general semantic/compiler refinement
between the two interpreters has not been proved. Existing linking, cost and service
refinement theorems still apply to their original `Program`/`Process` interfaces; they are
not silently extended to every new concurrent construct. There is no external parser or
production-code extractor.

## General mechanism and consensus results

`Mechanisms/Groves.lean` proves dominant truthfulness for Clarke-pivot payments with any
finite number of participants and any nonempty finite feasible outcome type. Valuations
are rational functions with no fixed magnitude bound, and a public outcome score can
include project costs. Allocation maximizes reported total welfare. Charges are
nonnegative, and nonnegative valuations imply individual rationality relative to zero.
A regression shows why the valuation sign premise matters. These are report-stage
mechanism theorems; unbounded reports do not automatically satisfy the bounded-utility
premises of the existing arbitrary-memory operational bridge. An application must supply
appropriate integrability and participation/funding conditions. These results do not
assert budget balance or coalition resistance.

`Consensus/GeneralQuorum.lean` generalizes the four-validator Boolean example to any
finite population and any decidable value type. With `f` the configured faulty set size
and `q` the threshold, `n + f < 2*q` ensures an honest member in quorum intersections.
The module proves honest vote uniqueness, provenance checks, persistent decisions,
snapshot and cross-time agreement, including private-memory coalition execution with
the attacker's identities matched to the fault set. The usual `n = 3*f + 1`,
`q = 2*f + 1` arithmetic also ensures enough honest identities can fill a quorum; this
arithmetic fact is not a termination theorem. The model remains one height with an ideal
authenticated vote board, without a leader/view-change or general reconfiguration protocol.

## Adaptive approximate privacy

`ApproximateComposition.lean` proves basic `(epsilon, delta)` composition. The first
release has a finite output type; the adaptive second release may have an arbitrary PMF
output type. Both epsilon and delta add. A transcript theorem retains the first release,
and `adaptive_transcript_budget` handles any finite number of adaptive releases over a
finite alphabet with the sums of their budgets.

The proof goes through an event-bound/positive-excess characterization and bounded test
functions. `event_bound_iff_excess` gives an exact finite-distribution characterization:
for fixed distributions and likelihood factor, the least admissible delta is the sum of
positive probability excesses. This is not an optimal universal composition theorem.

Regression tests use a mechanism that reveals a binary secret with probability 1/4 and
otherwise reports nothing. It satisfies `(0, 1/4)` privacy and fails pure DP for every
finite epsilon. A mechanism that stops further releases once the public history contains
a revelation exercises adaptive composition with a nonzero delta budget. This guards
against a composition theorem whose only examples happen to have delta zero.

## Dynamic and economic properties

Yes, these properties can be formalized even when a protocol-specific proof is absent.
`GameDynamics.lean` defines convergence to Nash, strict unilateral improvement dynamics,
a cost-efficiency implementation predicate (including equilibrium existence and
feasibility), and griefing bounds comparing outsider harm with the deviator's own loss.
The latter two are property interfaces, not universal protocol guarantees.

A generic theorem proves eventual stable Nash equilibrium, bounded by the initial
natural-valued potential, when every improving move decreases that potential and the
specified update dynamics holds. `Examples/UseCases/RoutingDynamics.lean` instantiates
it for the priced congestion-routing game. Its manifest now checks the potential and
convergence in addition to the earlier incentives, conservation and welfare results.
The bound counts the declared improving updates, not physical time under arbitrary
stalling. Mixed equilibria, alternative dynamics, coalition behavior or other welfare
comparators require their own statements and proofs.

The general perfect-recall tree compiler/converse, optimal universal approximate-DP
composition, automatic abstraction and universal protocol synthesis remain research
extensions. They do not prevent expressing a concrete protocol in Lean and proving a
chosen collection of safety, privacy, progress and strategic properties.
