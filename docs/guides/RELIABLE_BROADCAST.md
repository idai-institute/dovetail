# Validated asynchronous Byzantine reliable broadcast

Dovetail now contains a complete theoretical reliable-broadcast protocol: executable
local rules, symbolic safety and liveness proofs, an explicit fair scheduler,
probabilistic-arena and DSL connections, adversarial traces, a compiled demo, and a
24-requirement verification manifest.

The problem is reliable dissemination when the coordinator itself may be malicious.
For example, independent operators need to receive a consistent release proposal or
transaction batch. A compromised coordinator can send different proposals to different
operators, selectively withhold messages, or disappear after one operator accepts.
The protocol ensures that honest operators cannot accept different values, and that
one honest acceptance eventually propagates to all honest operators under fairness.
The application's public validity predicate can reject unacceptable proposals.

This is a validated, session-scoped formalization of **Bracha's double-echo broadcast**,
not a claim of a new broadcast algorithm. A primary research description appears as
Algorithm 1 in [Bonomi et al., *Practical Byzantine Reliable Broadcast on Partially
Connected Networks*](https://arxiv.org/pdf/2104.03673). The present implementation uses
full payloads and an ECHO threshold of `n - f`; its target network is fully connected
by ideal authenticated links. It does not implement the paper's partially connected
network optimizations.

## Run it

```sh
lake exe reliable-broadcast-demo
python3 scripts/dovetail.py check protocols/reliable-broadcast.json --model-only --strict-assumptions
python3 scripts/validate.py
```

The demo executes the actual Lean transition function. Its recovery trace has 50
commands. The faulty source sends `true` to nodes 1 and 2, but `false` to node 3.
Node 3 initially ECHOs `false`. Only node 1 initially accepts `true`. Subsequent
honest-to-honest messages cause all three honest nodes to accept `true`, including
node 3. A deliberately broken variant without READY amplification fails to recover.
Other traces show an honest source succeeding with a silent fault, duplicate-message
flooding failing to create a quorum, and a fork when the fault bound is exceeded.

The Boolean four-node traces are executable regression cases. The main correctness
proof ranges over **arbitrary `n`, arbitrary decidable payload types, arbitrary public
validation predicates, all permitted Byzantine messages, and unbounded executions**.
`tests/ReliableBroadcastRegressions.lean` also instantiates the full contract with
seven parties, two faults and natural-number payloads.

## Configuration and protocol

The protocol has a fixed configuration and a static fault model:

- `n` identified participants; designated source `sender`.
- Public fault bound `f`, with `3f < n`; a static faulty set `F` satisfies `|F| ≤ f`.
- A globally unique session identifier. It must distinguish sources, membership
  configurations and broadcast instances in any eventual multi-instance implementation.
- Source input `v₀` and a common deterministic, state-independent predicate `valid`.

The actual fault set is a proof/model parameter; honest participants need not know
which identities are faulty. Similarly, only the source initially needs its input.
Local quorum checks count all authenticated identities and use the public bound `f`.

Messages carry `(session, authenticated sender, phase, payload)`. Phases are INIT,
ECHO and READY. Payloads are public. Every recipient maintains its own authenticated
inbox and durable, initially empty ECHO, READY and delivery slots. Each slot is filled
at most once. Message counts use **distinct sender identities**, not packet counts.

```text
Source with pending input v₀:
    if honest, not started, and valid(v₀): multicast INIT(v₀)

Honest participant i:
    on the first valid INIT(v) received from the designated source:
        fill the ECHO slot with v; multicast ECHO(v)

    if the READY slot is empty and valid(v), and either:
        local inbox contains ECHO(v) from at least n-f distinct senders, or
        local inbox contains READY(v) from at least f+1 distinct senders:
            fill the READY slot with v; multicast READY(v)

    if the delivery slot is empty and valid(v), and
       local inbox contains READY(v) from at least 2f+1 distinct senders:
        fill the delivery slot with v
```

READY and delivery need not match a participant's own ECHO. That is essential when
the source equivocates. The full payload travels with READY, so a recipient need
not receive INIT directly from the source to accept the value.

`Model.step` is an executable transition function. Its commands include starting,
faulty message injection, individual message receipt, each local protocol operation,
and idling. The scheduler may choose commands in any order. Invalid commands stutter.
Faulty identities may authenticate arbitrary values, phases and session identifiers.
They may target recipients selectively: the scheduler is never required to deliver
faulty-origin messages. Honest identities cannot be used by the injection command.
Stale sessions are rejected, and repeated receipt is idempotent.

An honest slot represents an atomic durable multicast enqueue. `Sent` expands that
slot into permission to deliver its packet to any receiver; filling the slot does
**not** fill anyone's inbox. The sent-message relation is a semantic link model, not
a public quorum oracle consulted by participants. Local ECHO/READY/delivery guards
read only the recipient's own inbox and local slots. Byzantine injected messages are
also recorded for authentication. The network may delay, reorder and duplicate
packets; safety does not require it to deliver anything.

## Proved contract

All names below are in `Dovetail.Consensus.ReliableBroadcast`.

| Guarantee | Precise scope | Main theorem |
|---|---|---|
| Agreement | Any two honest acceptances, at any two times in an execution, have the same value; no fairness assumption | `cross_time_agreement` |
| Honest-source integrity | An accepted value equals the honest source's input | `integrity` |
| No fabrication | An accepted value was authenticated in an INIT by the designated source, even if that source is faulty | `no_fabrication` |
| External validity | Every accepted value satisfies the configured public predicate | `Safe.delivered_valid` / `Correct.external_validity` |
| Finality / at-most-once delivery | An occupied delivery slot never changes or clears | `step_extends`, `run_extends`, `Correct.finality` |
| Honest-source validity | With fair delivery and processing, a valid honest pending broadcast eventually reaches every honest participant | `validity` |
| Faulty-source totality | With fair delivery and processing, one acceptance implies eventual acceptance of that same value by all honest participants | `totality` |
| Replay and impersonation rejection | Stale-session receipts and attempts to inject under honest identities leave state unchanged | `stale_message_rejected`, `spoofed_send_rejected` |
| Deduplication | Receiving an already present packet leaves state unchanged; voter sets count identities | `repeated_receive_idempotent`, `Scenarios.duplicate_flood_rejected` |
| Sound local equivocation evidence | Two different authenticated values from one identity in the same phase/session cannot falsely accuse an honest identity | `equivocation_evidence_sound` |
| Communication | Logical honest transmissions, including loopback, are at most `n*(1+2*(n-|F|)) ≤ 2n²+n` | `honest_transmission_bound`, `quadratic_transmission_bound` |
| Fairness is satisfiable | An explicit cyclic task scheduler is fair for every finite payload alphabet and configuration | `fairRun_fair`, `fair_execution_exists` |

`Correct` in `Specification.lean` collects the seven central semantic guarantees;
`correct C resilient` proves the entire contract. The remaining theorems supply
operational integrity, resources, evidence and boundaries. The delivery slot models
an application's single acceptance event: calling a disabled delivery command again
does not emit a second acceptance. The model does not separately implement application
callbacks, crashes during callbacks, or external exactly-once effects.

The communication metric counts each durable honest multicast slot as `n` logical
transmissions. Honest ECHO and READY slots are filled once; the source starts once.
This is not a byte-complexity bound, a retransmission bound, an adversarial-traffic
bound, or a bound on the inbox storage consumed by malicious flooding.

Equivocation evidence is receiver-local authentication evidence. Authenticated links
do not provide transferable digital signatures. No theorem claims that every
recipient will obtain evidence, or that a faulty identity can be economically punished.

## Why the proof is substantive

The induction in `Safety.lean` establishes authentication of every received packet,
INIT provenance of each honest ECHO, an ECHO-quorum origin for every honest READY,
and a READY quorum for every acceptance. None of these conclusions is an axiom or
an assumed field of the network implementation.

An honest READY obtained from `n-f` local ECHOs has its origin immediately. For a
READY obtained from `f+1` other READY messages, at least one sender is honest; its
earlier READY already has an ECHO-quorum origin by induction. This rules out a
circular chain of READY messages without an original ECHO quorum.

Two ECHO quorums must share an honest identity because
`n + |F| < 2*(n-f)`. That identity's persistent ECHO slot cannot contain two values.
Consequently all honest READY values, and then all accepted values, agree. Persistent
slots lift this argument from one state to acceptances at different times.

For totality, an accepted value has at least `2f+1` READY senders, hence at least `f+1`
honest READY senders. Fair delivery eventually puts those honest READYs in every
honest inbox. The amplification rule enables every honest node to send READY for
that value. There are at least `n-f ≥ 2f+1` honest nodes, so their messages eventually
allow every honest node to accept. The faulty source need not cooperate further.

For honest-source validity, the proof constructs the INIT → ECHO → READY → delivery
progress chain. It derives quorum availability from delivered honest messages rather
than assuming a quorum or an eventual decision.

## Foundation extensions

`Dovetail/Protocol/Async/Execution.lean` adds labeled infinite executions with arbitrary
command histories, a weak-fairness progress rule, and a finite collection theorem:
finitely many persistent eventual facts can be gathered at a common finite time.
That last theorem connects per-message eventual delivery to a recipient's actual quorum.

`Async/Scheduler.lean` gives a cyclic scheduler and proves recurrence of every task.
`ReliableBroadcast/Schedules.lean` constructs a finite task list for each finite
payload alphabet, proves that it covers all enabled honest tasks, and obtains a fair
execution. The generic task enumeration uses Lean's mathematical `Finset.toList` and
is noncomputable; the protocol transition function and demo command lists are executable.
`CountableSchedules.lean` now additionally gives an executable dovetail schedule for
any `Encodable` payload type, including unbounded natural numbers and byte strings.
Each task recurs arbitrarily late; fairness and actual honest termination are proved.
The safety and liveness theorems still do not require countability or a finite alphabet;
the constructive scheduler has the additional encodability condition.

`Async/Arena.lean` embeds the same machine in the original probabilistic arena API.
The scheduler observes the **entire history**, so deterministic cycling and adaptation
to prior messages are representable. `run_schedule` proves exact probability-one
agreement for every deterministic schedule. `ofArenaPath` projects every supported
arena path using its actual recorded commands, and `arena_totality` transports the
progress theorem back to those paths. Safety covers arbitrary randomized full-history
schedulers; progress is universal over fair paths, not merely almost sure.

The original arena's participant action type remains Unit: it represents a maximally
informed scheduler, not an economic incentive game. The integration layer now supplies
actual local `Process` programs and a selected-actor interpreter, with a proved equality
to every transition and finite command trace. The service and arena bridges therefore
have a checked local implementation beneath them. This actor interpreter does not
change the older pre-environment `Processes.Activation` mask semantics and does not
claim a compilation to the separate dynamic `Concurrent.Code` runtime.

## Assumptions and policies

`ReliableBroadcastAssumptions.lean` uses a **raw** state/action trace as its subject.
The subject does not contain a proof that it follows the protocol. Thus conformance
to authenticated links, honest local code and persistent state is a separately
registered and bannable premise, rather than a hidden proof field in the subject.
The manifest's policy subject is the representative four-node Boolean instance; the
underlying protocol theorem has the wider symbolic scope described above.

| Conditional claim | Required registered premises |
|---|---|
| `broadcast/agreement` | Authenticated persistent transition conformance; Byzantine bound |
| `broadcast/totality` | Those two; eventual honest message delivery; fair honest processing |
| `broadcast/honest-source-validity` | All four; honest source; valid source input |

Network fairness and local processing fairness are independent predicates on which
enabled commands actually execute. `fair_iff_parts` proves that their conjunction is
exactly the fairness used in the protocol proof. The joint satisfiability witness is
an explicit fair execution with an honest source and valid input.

For example, agreement survives banning every responsiveness and source-honesty premise:

```sh
python3 scripts/dovetail.py check protocols/reliable-broadcast.json --strict-assumptions \
  --claim broadcast/agreement --allow-package authenticated-resilient-machine \
  --ban-assumption network/eventual-honest-delivery \
  --ban-assumption participants/fair-local-processing --ban-assumption sender/honest
```

Totality needs the progress package but still does not need an honest source:

```sh
python3 scripts/dovetail.py check protocols/reliable-broadcast.json --strict-assumptions \
  --claim broadcast/totality --allow-package authenticated-resilient-machine \
  --allow-package asynchronous-progress --ban-assumption sender/honest
```

Adding `--ban-assumption network/eventual-honest-delivery` to the latter command
rejects the claim. Banning model conformance rejects agreement. The policy regressions
exercise these distinctions through the real CLI.

The bundle certificate is a closed proof of **model and conditional theorems**. Its
empty external dependency list does not establish that a particular physical system
satisfies their premises. Choose the named conditional claims when reviewing the
required assumptions of an observed execution. Packages grant permission to rely on
a premise; they do not supply evidence that it holds.

## Checked limitations

- `faulty_sender_fair_silence`: a malicious source can stay silent forever in a fair
  execution, with no value delivered. Reliable broadcast does not compel a faulty
  source to originate a message and does not solve consensus or total ordering.
- `no_uniform_deadline`: for every proposed finite deadline, a fair execution exists
  with no acceptance by that deadline, even for an honest source. The deadline is
  an execution-step index; this model has no physical clock. No bounded-delay or
  wall-clock availability claim is made.
- `Scenarios.excessive_faults_fork`: two faults in the four-node, `f=1` configuration
  can cause honest nodes to accept opposite values.
- `Scenarios.relay_removal_breaks_recovery`: the same 50-command recovery schedule
  fails after deleting READY amplification. This is a finite mutation witness, not
  a separate universal impossibility theorem about every altered broadcast protocol.
- Authentication, common configuration/session uniqueness and durable honest state
  are theoretical substrate requirements. Cryptographic channels, network parsers,
  recovery after durable-state loss, membership changes within an instance and adaptive
  corruption need further models.
- The predicate is shared and state-independent. Acceptance does not establish
  transaction execution, cross-instance order, freedom from double-spending across
  broadcasts, or application correctness beyond that predicate.
- There is no privacy, incentive, admission-rate or denial-of-service guarantee.
  Byzantine identities may send unboundedly many distinct messages. Epoch retirement,
  garbage collection and cross-session privacy beyond state isolation are not proved.

## Source map and readiness

| Source | Purpose |
|---|---|
| [Model.lean](../../Dovetail/Consensus/ReliableBroadcast/Model.lean) | Messages, local inboxes, guards and executable steps |
| [Safety.lean](../../Dovetail/Consensus/ReliableBroadcast/Safety.lean) | Inductive origin/authentication proofs, quorum uniqueness and cross-time agreement |
| [Liveness.lean](../../Dovetail/Consensus/ReliableBroadcast/Liveness.lean) | Derived honest-source validity and faulty-source totality |
| [Fairness.lean](../../Dovetail/Consensus/ReliableBroadcast/Fairness.lean), [Schedules.lean](../../Dovetail/Consensus/ReliableBroadcast/Schedules.lean), [Boundaries.lean](../../Dovetail/Consensus/ReliableBroadcast/Boundaries.lean) | Separate fairness premises, constructive scheduler and infinite counterexamples |
| [Guarantees.lean](../../Dovetail/Consensus/ReliableBroadcast/Guarantees.lean), [Specification.lean](../../Dovetail/Consensus/ReliableBroadcast/Specification.lean) | Integrity, evidence, cost and the complete contract |
| [Scenarios.lean](../../Dovetail/Consensus/ReliableBroadcast/Scenarios.lean) | Actual good, malicious and mutated transition traces |
| [Bundle](../../Dovetail/Examples/ReliableBroadcast.lean), [assumptions](../../Dovetail/Examples/ReliableBroadcastAssumptions.lean) | Requirements, typed premises, arguments and packages |
| [demos/ReliableBroadcastDemo.lean](../../demos/ReliableBroadcastDemo.lean) | Compiled reference runner |
| [Lean regressions](../../tests/ReliableBroadcastRegressions.lean), [demo/policy tests](../../tests/test_reliable_broadcast.py) | Semantic, demo and policy regressions |

The routine library audit now selects declarations by defining module as well as
public namespace, covering unreferenced private helpers. It rejects unfinished proofs
and extra logical axioms; only Lean's standard `propext`, `Classical.choice` and
`Quot.sound` are permitted. Concrete traces use kernel reduction, not `native_decide`.

The result is ready as a proved theoretical broadcast component and as a template
for another asynchronous protocol. The executable reference runner is not a deployed
network service or a verified implementation of the authenticated-link substrate.

## Local programs, shared sessions and crash/restart integration

The additional [integration bundle](../../Dovetail/Examples/ReliableBroadcastIntegration.lean)
checks nine generic requirements:

```sh
python3 scripts/dovetail.py check protocols/reliable-broadcast-integration.json --model-only --strict-assumptions
```

`Programs.lean` separates the public parameters from the fault configuration. An honest
handler receives only its own inbox, its persistent INIT/ECHO/READY/decision slots, and
a scheduling instruction. Only the designated source receives its input. The handler
has no access to the fault set, other nodes' memory, or global send evidence. Local
quorum guards are computed by the handler; the substrate authenticates network events
and restricts commits to the selected identity's own state. `interpreter_refines` and
`run_refines` connect actual `Process.resume` evaluation to the original proved machine.
The scheduler supplies candidate values/tasks; no efficiency bound for that enumeration
is claimed.

`Async.Composition` supplies a shared processor taking one tagged session step at a time.
Every projection is an original execution with explicit idle steps for other sessions.
Agreement therefore survives arbitrary interleavings. Fairness of continuously enabled
**tagged tasks** transfers to each session and gives validity/totality; mere fairness
of the processor without fairness between sessions would not suffice.

`Sessions.shared_transport_refines` proves more than disjoint-memory isolation. A common
transport authenticates a packet against the union of all send logs, then routes using
its public session identifier. Unique session identifiers make this operation exactly
match the session product. A packet routed to the wrong session is rejected. The logs
represent durable multicast obligations; bounded physical queues, retries, storage
contention and denial of service are not modeled as resource bounds.

`Async.Suspension` adds crash and restart commands. A crash suspends local processing;
network messages may remain buffered in the durable inbox. Restart preserves all state.
Agreement holds with arbitrary crashes. Totality follows after eventual task availability
under fairness of available enabled tasks. State loss and rollback are outside this
recovery theorem.

`Contracts.lean` now provides **generic** raw-trace contracts for arbitrary committee
sizes and payload types. Initialization, authenticated network transitions, actual local
program execution with persistent commits, and the fault threshold are separate
predicates. The integration manifest exposes a representative four-node instance:

```sh
python3 scripts/dovetail.py check protocols/reliable-broadcast-integration.json \
  --strict-assumptions --claim broadcast/generic-local-program-agreement \
  --allow-package authenticated-session-network \
  --allow-package durable-honest-processes
```

Either network or processor conformance can be banned independently. The generic
contract theorem is not restricted to this CLI representative.

Each session still has fixed membership and a static Byzantine set. Separate sessions
may use different configurations, but their composition does not establish a committee
handover invariant, total ordering, or safe state garbage collection. Adaptive/mobile
corruption within an instance and recovery with lost persistent state remain additional
protocol problems. This work supplies local-code, transport, interleaving, scheduling
and durable-restart proofs; it does not make those stronger claims implicitly.
