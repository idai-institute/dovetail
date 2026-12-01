# Rust channel machines: team guide and executable walkthrough

> **Stale.** This prototype is a retired direction: kept for reference, not developed,
> and not checked in CI (the *Rust and WebAssembly* workflow runs only by hand).
> Do not build new work on it.

This guide explains the implemented Rust → Dovetail prototype, its machine state,
its runnable environments, and exactly what its proofs establish. It is intended
for protocol authors, reviewers and LLM coding agents. No Lean background is
required for the walkthrough; the precise definitions and proof boundaries follow it.

**Status:** an executable compiler for a restricted Rust subset, with checked
lowering and instruction-interpreter results. It is not yet a verified compiler
for arbitrary Rust or a proof of a complete network deployment.

Reference: *Dovetail by example — A mathematical guide*, supplied as
`dovetail-mathematical-reference.pdf`, 88 pages, source baseline `d5ff0777f78b`.
Page references below use its printed page numbers. That reference predates this
Rust implementation. This guide describes the implementation inspected and tested
on 2026-09-23; theorem statements and freshly checked reports take precedence.

## Reading paths

- **First read:** [overview](#1-overview), [worked example](#2-source-to-runtime-to-lean),
  [guarantees](#6-what-is-proved), [tradeoffs](#9-strengths-and-limitations).
- **Implement or debug:** [state contract](#3-machine-state-and-transitions),
  [effects and adapter](#4-channels-tasks-and-the-adapter), [file map](#10-code-map).
- **Review or use an LLM:** [mathematical connection](#5-connection-to-the-formal-model),
  [tests](#8-end-to-end-tests), [claim rules](#11-contract-for-llm-assisted-work).

## 1. Overview

A channel machine is a small interpreter. Its program is a list of instructions;
its memory is a list of scalar registers plus a program counter and status.
Computation advances explicitly. Communication pauses the machine with a request.
An environment supplies a reply, failure or cancellation to resume it.

`RustMachine.lean` **is an executable mathematical interpreter**, and also contains
proofs about that interpreter. It does not parse Rust, open sockets, or implement
an operating-system scheduler. `rust/src/runtime.rs` implements instruction
execution in Rust and separately implements a native task executor and transport.

```text
Rust protocol (.rs)
   │ pinned rustc HIR types + syntax exporter [trusted extraction]
   ▼
Structured commands ── checked lowering ──► scalar instructions / object JSON
   │                                           │
   │ Lean source semantics                     ├─► embedded object + Rust interpreter
   │                                           │      └─► native executable + adapter
   └───────────────────────────────────────────┴─► Lean definitions + checked claims
                                                      │
                                                      └─► Dovetail controllers in an arena
```

The source uses familiar `async`/`.await`, but the generated executable runs the
exported machine. The effect functions in `rust/src/lib.rs` are specification
signatures with `unreachable!()` bodies. Running those functions directly in a
normal async executor is not the execution path. Run the compiler's generated
`node` executable or the WebAssembly demo.

The adapter supplies meaning for effects: queues, permissions, clocks, randomness
and services. The same local machine can be placed in different environments;
properties that depend on delivery or authorization must name that environment.

## 2. Source to runtime to Lean

The checked-in example is [receive_increment.rs](../rust/examples/receive_increment.rs):

```rust
pub async fn increment() -> u64 {
    let value = dovetail_machine::recv(0).await;
    value + 1
}

pub async fn sender(value: u64) -> u64 {
    dovetail_machine::send(0, value).await;
    0
}
```

The [environment file](../rust/examples/receive_increment.json) starts two native
processes. Node 0 runs `increment`; node 1 runs `sender(41)`. Channel 0 has capacity
one, permits node 1 to send and node 0 to receive. A channel number is a name;
knowing it does not grant permission.

### Run the actual Rust nodes

Run commands from the repository's `dovetail` directory. Install the pinned Rust
nightly and `rustc-dev` as described in [setup](../rust/README.md). Lean checks also
require the root Lean 4.19.0 dependencies. Output directories must be new.

```sh
python3 scripts/rust_machine.py build rust/examples/receive_increment.rs \
  --out /tmp/channel-build
python3 scripts/run_rust_machine.py /tmp/channel-build/node \
  rust/examples/receive_increment.json
python3 scripts/run_rust_machine.py /tmp/channel-build/node \
  rust/examples/receive_increment.json --tcp
```

Both transports return 42 from node 0 and 0 from node 1. The runner records a
`sent` event and a `delivered` event for value 41. Completion-event order may vary.
`build` produces executable code but does not check Lean proofs.

### What the compiler emits

For `increment`, the generated Lean instruction definition is:

```lean
def incrementSource : List Instruction :=
  [.call .recv [.constant 0] 1 1,
   .set 0 (.binary .add (.register 1) (.constant 1)) 2,
   .halt (.register 0)]
```

Here `incrementSource` means an instruction list generated from source, not the
original Rust text. The machine has two registers. The receive result goes to
register 1; the addition result goes to register 0.

Starting from `pc = 0`, registers `[0, 0]`, `running`, no cancellation:

| Input | Resulting pc | Registers | Status / meaning |
| --- | --- | --- | --- |
| `tick` | 0 | `[0, 0]` | `waiting(recv [0], destination 1, next 1)`; issue receive once |
| `tick` while waiting | 0 | `[0, 0]` | Unchanged; no delivery has occurred |
| `reply 41` | 1 | `[0, 41]` | `running`; environment delivered the scalar |
| `tick` | 2 | `[42, 41]` | `running`; checked addition succeeded |
| `tick` | 2 | `[42, 41]` | `returned 42` |
| Any later input | 2 | `[42, 41]` | Unchanged; return is terminal |

The sender and queue are outside this local state. A local `reply 41` alone does
not prove that node 1 sent 41; that connection is an environment obligation.

### Check the Lean claims

[receive_increment-claims.json](../rust/examples/receive_increment-claims.json)
contains the exact propositions and proof terms. The main claim is universal over
all nonoverflowing receive values:

```lean
∀ n : Nat, n + 1 < wordLimit →
  (run Generated.incrementSource
    (⟨0, [0, 0], .running, false⟩ : State)
    [.tick, .reply n, .tick, .tick]).status = .returned (n + 1)
```

Its supplied proof is:

```lean
by
  intro n h
  have hn : n < wordLimit := by omega
  simp_all [Generated.incrementSource, run, step, execute, Expr.eval,
    evalBinary, checked, store, Effect.arity, wordLimit]
```

A second claim checks that receiving `wordLimit - 1` and then adding one produces
`.fault 1`, with proof `by decide`. It takes three inputs to reach that fault;
there is no final successful halt.

```sh
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 \
  python3 scripts/rust_machine.py check rust/examples/receive_increment.rs \
  --claims rust/examples/receive_increment-claims.json --out /tmp/channel-checked
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 \
  python3 scripts/rust_machine.py recheck /tmp/channel-checked
```

`check` validates lowering, object encoding and the supplied claims, then audits
their dependencies. `recheck` verifies the recorded inventory and hashes and
rebuilds/re-extracts/checks in fresh scratch space. It needs the recorded checkout
and toolchains. On this shared host, use the limiter for every Lean command and
run only one proof build/check at a time.

The claim guarantees the result **given the specified inputs**. It does not prove
that a sender eventually runs or that a network eventually delivers. Inserting
waiting ticks before delivery preserves the waiting state; proving eventual
delivery needs separate scheduling and environment premises.

### Evidence to inspect or share

| Generated artifact | Meaning |
| --- | --- |
| `source.rs`, `typed-source.json`, MIR dump | Source and compiler evidence; MIR is retained, not used as the extraction input |
| `source-machine.json`, `object.json` | Structured source representation and executable scalar object |
| `node.rs`, `node` | Generated wrapper embedding the object, and compiled native executable |
| `Statements.lean` | Definitions and exact propositions, including lowering/encoding obligations |
| `Generated.lean` | Proofs of those propositions, including supplied claims |
| `report.json`, claim files, logs | Status, fingerprints, resolved claims and audit results |

Read individual claim statuses and the audit. A report can prove model claims
while correctly retaining `runtime_correspondence: not-proved`.

## 3. Machine state and transitions

### Three distinct kinds of state

| Layer | State it owns | What it does not contain |
| --- | --- | --- |
| One machine | `pc`, `registers`, `status`, `cancelRequested` | Channels, sockets, task registry, wall clock |
| Native node executor | Per-task machine states, function IDs, parent IDs, request sequence numbers, ready queue | Other nodes' private registers |
| Environment / formal arena | Queues, allowed operations, observations, service state, events and scheduling rules, as specified | An automatic proof that concrete transport satisfies these rules |

In Lean, `State.pc : Nat` selects the next instruction; `registers : List Nat`
stores words. Reads and writes enforce the `u64` bound `0 ≤ value < 2^64`.
The executable uses `usize` indices and `u64` words. Arbitrary Lean states can
contain unrepresentable numbers; the native-interpreter theorem restricts itself
to representable states.

`status` is one of:

- `running`: a tick may execute the instruction at `pc`.
- `waiting(request, destination, next)`: retain the request and continuation until
  an input arrives. `pc` remains at the call; `next` is the continuation address.
- `returned(value)`, `fault(code)`, `cancelled`: terminal states.

`cancelRequested` records a deferred cancellation while running. Cancellation is
cooperative: it is acted on at the next effect call, before evaluating its
arguments. Local computation can continue and even return before another call.
A locally diverging computation need not observe cancellation.

### Complete input transition table

| Current status | `tick` | `reply v` | `failure c` | `cancel` |
| --- | --- | --- | --- | --- |
| Running | Execute current instruction; missing instruction faults 2 | Fault 3 | Fault 3 | Set cancellation flag |
| Waiting | Unchanged | Store `v`, advance to saved `next`, become running; invalid store faults 1 | Fault `c` | Become cancelled |
| Returned / fault / cancelled | Unchanged | Unchanged | Unchanged | Unchanged |

A waiting reply does not validate the effect's semantic contract. For example,
`sample(bound)` requires an environment that actually supplies an appropriate
value/distribution; the generic machine only validates scalar representability.
`failure c` can carry an environment-defined code, not only the conventional
codes listed below.

### Instruction contract

| Instruction | Operation |
| --- | --- |
| `set destination expression next` | Evaluate, checked store, advance |
| `branch condition yes no` | Zero selects `no`; nonzero selects `yes` |
| `jump next` | Set `pc` |
| `call effect arguments destination next` | Evaluate arguments, check arity, enter waiting; pending cancellation takes priority |
| `halt expression` | Evaluate and return, or fault on evaluation failure |

Expressions are constants, register reads and binary operations. Addition and
multiplication fault on overflow; subtraction faults on underflow; division and
remainder fault on zero divisor. Comparisons yield 0 or 1. Boolean operators use
zero/nonzero and short-circuit, so an unevaluated right operand cannot fault.
There is no implicit wrapping arithmetic.

Object opcodes are `set=0`, `branch=1`, `jump=2`, `halt=3`; effects occupy 4–14.
Decoding checks opcode and basic operand shape. Effect arity is checked during
execution. `run` folds `step` over a finite input list. Totality of each step does
not imply termination of an unbounded program.

## 4. Channels, tasks and the adapter

An **adapter** is the implementation connecting abstract requests to an actual
environment. The provided Python broker launches native nodes and handles queues,
permissions and external replies. The native Rust executor handles local task
effects. The browser adapter instead holds all participants and queues in one
WebAssembly instance. None of these adapters is synonymous with the Lean model.

### Effects and their current realization

| Opcode | Rust operation | Arguments | Current behavior |
| --- | --- | --- | --- |
| 4 | `send` | channel, value | Wait for bounded queue admission; reply 0. Admission is not receiver processing |
| 5 | `recv` | channel | Wait for and remove the oldest message; reply with its value |
| 6 | `recv_until` | channel, deadline | Receive or fault 7; an already queued message wins at the broker's current clock |
| 7 | `sleep_until` | deadline | Reply 0 after broker clock reaches deadline |
| 8 | `sample` | exclusive bound | Broker uses seeded PRNG; bound zero faults 1; not cryptographic randomness |
| 9 | `service` | port, argument | External contract boundary; supplied broker rejects unconfigured services with fault 8 |
| 10 | `yield_now` | none | Native executor supplies a local scheduling opportunity and result 0 |
| 11 | `spawn` | function index, scalar argument | Create child in the same node/principal; reply with task ID |
| 12 | `join` | task ID | Parent waits for child result; child fault/cancellation propagates |
| 13 | `cancel` | task ID | Parent requests child cancellation; admitted effects are not rolled back |
| 14 | `emit` | value | Broker records explicit public output and replies 0 |

Broker deadlines use elapsed milliseconds in the development runner. They are
not Dovetail global transition counts and do not establish a real-time guarantee.
Permissions are configured by node identity, with separate sender/receiver lists;
child tasks share their node's authority. The current Rust API has no dynamic
channel allocation or capability-grant effect.

The native executor runs each ready task through local instructions until an
effect or terminal state. A tight local infinite loop can starve other tasks in
that node. Separate nodes are separate OS processes, but this alone gives no
formal fairness or latency guarantee.

### Wire contract and cancellation

External communication uses newline-delimited JSON. A request identifies its
`node`, `task`, `sequence` and `{effect, arguments}`. A response identifies `task`
and `sequence` and contains exactly one non-null `value` or `error`. The broker
checks that a message's node identity matches its connection.

Sequence numbers prevent stale replies from resuming a different pending
operation. They do not provide durable exactly-once delivery, crash recovery or
payment replay protection. Cancelling a pending send cannot undo a send already
admitted to the queue. Terminal machines ignore late inputs.

Conventional faults are: **1** arithmetic/register; **2** invalid instruction;
**3** unexpected reply/failure; **4** task capacity; **5** cancelled child join;
**6** denied capability; **7** timeout; **8** unavailable service. Transport and
initialization errors may instead terminate execution with an I/O error. Check
`faults` in a runner report: `status: completed` means the run finished, not that
every machine succeeded.

## 5. Connection to the formal model

The PDF's controller has the shape
`k_i(type_i, view_i, memory_i) → Distribution(action_i, memory_i')` (pp. 7, 58).
For an honest compiled participant:

- Its private memory is the machine state.
- A supplied mapping converts its permitted arena view to one machine input.
- `step` computes the next state deterministically.
- Entering waiting produces an optional request, mapped to an arena action.
- Repeated waiting ticks produce no duplicate request.

The deterministic step becomes a point-mass distribution (`PMF.pure`). Randomness
can enter through the environment and its observations/replies. Other Dovetail
controllers, including deviators, may be probabilistic and retain private memory.

The **arena** determines what requests actually do, who can observe results, and
how histories and public events grow. A controller requests a send; it does not
unilaterally choose the resulting global queue state. The global execution joins
arena state/history with participants' private memory (PDF pp. 3, 7, 58).

`RustMachineProcess.lean` supplies the connection. Its context theorem preserves
global execution laws when replacing structured-source controllers by certified
lowered machines in the **same fixed arena**, with corresponding initial states
and unchanged view/input/action mappings, environment and schedule. Separate
results preserve this comparison with arbitrary selected deviators and pooled
coalition controllers. Malicious participants are not restricted to honest Rust
program transitions.

This is why the result is useful for incentives and communication protocols:
compiled honest behavior can be substituted into a larger strategic model without
silently removing the adversaries. It does not invent utilities, prove an
equilibrium, or establish delivery fairness for every compiled program.

### Differences from the supplied PDF

| Reference | Connection and implementation boundary |
| --- | --- |
| pp. 3–5: states, delivery, schedules | Local steps and external replies are separate. Fairness and wall-clock deadlines remain explicit premises |
| pp. 6–7, 58: kernels and private-memory controllers | Machine steps embed as deterministic controllers; abstract controller expressiveness does not mean arbitrary controllers compile to Rust |
| pp. 10, 54: dependent typed services | General Dovetail services can have dependent request/reply types; this Rust ABI carries scalar words |
| pp. 11, 34, 32: conformance and refinement | Model-to-model preservation is proved; physical adapter conformance is an additional obligation |
| p. 68: capability channels | PDF receive is nonblocking (`none` for empty/unauthorized), with allocation/grant. Rust receive blocks; permissions are configured; denial faults; queues are bounded |
| p. 70: tasks | Both distinguish tasks from principals and restrict joins. Rust adds finite limits and fault/cancellation conventions; no equivalence to that concurrent interpreter is claimed |
| pp. 76–78: combinatorial auction | PDF uses a finite feasible menu, valuation tables, escrow and atomic settlement. The Rust demo implements a smaller scalar second-price reporting game |

A proposed proof about the PDF's channel or auction model cannot be transferred
to the Rust adapter merely because operations share names.

## 6. What is proved

| Layer | Established result | Boundary |
| --- | --- | --- |
| Rust text → structured commands | Pinned rustc type/resolution checks and exporter validation | Extraction and aggregate layout are trusted, not a Rust semantics proof |
| Structured commands → scalar instructions | `LoweringCertificate`, step/execution/trace preservation and corresponding progress results | Begins at exported structured commands |
| Object encoding → Lean instruction execution | Decode certificate and step/execution correspondence | Both sides here are Lean semantics |
| Machine → Dovetail controllers | Context, deviation and coalition preservation under memory erasure | Same arena and interfaces; does not certify a concrete broker |
| Native Rust instruction interpreter | Separately extracted arithmetic, expressions, `step` and finite step-call sequences agree for decoded code and representable states | Excludes task initialization/loop, JSON, transport, resource exhaustion and code generation |
| Individual protocol claim | Exactly the proposition supplied and accepted by the checker | No automatic proof of all desirable protocol properties |

A `Certificate source object` in `RustMachine.lean` means
`decodeProgram object = some source`. The identifier `source` here names a Lean
instruction list. It is not a certificate of parsing or compiling original Rust.

The separate native result uses Hax/Charon/Aeneas extraction and trusted primitive
models. See [native verification](../rust/README.md#checks-and-remaining-plan).
The actual proof files are [RuntimeProof.lean](../rust/verification/RuntimeProof.lean)
and its companion expression/arithmetic proofs. Root certificates use Lean
4.19.0; the native extraction uses Lean 4.31 and a byte-identical copy of the
machine model. There is no cross-version `.olean` composition.

The locally retained audit report at
`rust/evidence/runtime-20260922-v3/report.json` records
`interpreter_correspondence: proved` and `runtime_correspondence: not-proved`.
Evidence directories are Git-ignored; a fresh clone must reproduce the report
using the native verification instructions above, or receive the evidence bundle
separately. Check its fingerprints against your checkout before relying on it. Native
`run_correct` composes extracted instruction calls; it does not prove the actual
cooperative executor loop. In particular, one formal controller activation is
one machine step, whereas the native executor batches local steps until an effect.
A concrete scheduling/refinement proof still has to justify that realization.

The independent claim auditor verifies exact proposition types and their logical
dependencies, permitting only `propext`, `Classical.choice` and `Quot.sound`.
This rules out accepting `sorryAx` as a proof. It does not turn omitted modeling
assumptions into facts about a deployed system.

## 7. Auction and browser example

[auction.rs](../rust/examples/auction.rs) has one auctioneer and four bidders.
Allowed bids and values are 0..3; lower bidder index wins ties. The outcome is
`winner * 4 + secondHighestBid`. For bids `[3, 2, 1, 0]`, bidder 0 wins, price is 2,
and encoded outcome is 2. With truthful values its utility is `3 - 2 = 1`;
losers' utilities are zero. Any submitted bid above 3 takes the abort path,
returning 16 to all participants.

[auction-claims.json](../rust/examples/auction-claims.json) checks settlement for
all 256 valid profiles, truthful Nash equilibrium, and individual rationality for
the compiled reporting game. [RustAuction.lean](../Dovetail/Examples/RustAuction.lean)
connects machine execution to the existing Vickrey model. Its service contract
supplies binding authenticated bids and acknowledges outputs. Its driver uses a
128-step budget. The claims do not cover withholding, arbitrary timing deviations,
coalition resistance, escrow, bank transfers or payment conservation.

For a native web demo run `python3 scripts/auction_web.py`. Each request executes
five Rust processes over loopback TCP. For a frontend-only demo:

```sh
rustup target add wasm32-unknown-unknown --toolchain nightly-2026-08-18
python3 scripts/build_auction_site.py --out /tmp/auction-site
node tests/test_auction_wasm.mjs /tmp/auction-site
python3 -m http.server 8080 --bind 127.0.0.1 --directory /tmp/auction-site
```

The static site can be hosted on GitHub Pages with relative asset paths. Its Rust
WebAssembly interpreter runs all five participants and FIFO queues in one browser
instance. This is real compiled Rust execution, with simulated communication and
no participant isolation. The Wasm adapter and 32-bit target are outside the
native extraction proof. Entered private values affect the UI payoff calculation;
only submitted bids are sent to protocol nodes. No actual funds move.

## 8. End-to-end tests

The maintained [walkthrough test](../tests/test_rust_channel_walkthrough.py) compiles
the checked-in source afresh and executes its generated binary. It does not
reimplement the protocol in Python.

```sh
# Native execution only; the Lean test is explicitly reported as skipped.
python3 tests/test_rust_channel_walkthrough.py -v

# Native execution plus the two Lean claims and certificate audit.
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 DOVETAIL_RUST_LEAN=1 \
  python3 tests/test_rust_channel_walkthrough.py -v
```

| Check | What a failure would expose |
| --- | --- |
| Two processes, pipes and TCP; inputs 0 and 41 | Compiler/object/runtime/broker integration no longer returns 1 and 42 |
| Two processes, maximum `u64` | Overflow no longer produces fault 1 |
| Missing receive permission | Broker no longer enforces denial as fault 6 |
| Authorized receive with no sender | Runner incorrectly treats lack of delivery as completion; test expects timeout |
| Native `--step` trace | Waiting no longer stutters, cancellation is undone by a late reply, or success trace changes |
| Lean claims and independent audit | Universal arithmetic claim, overflow claim or certified lowering no longer checks |

**Recorded result, 2026-09-23:** the proof-enabled command passed all four test
methods, including six two-process runs, both claims and the audit. TCP requires
permission to open local sockets. The first sandboxed attempt could not open
sockets; the complete run passed under the authorized resource-limited runner.
The test suite is included in the regular Rust CI step with Lean enabled.

Related maintained coverage: [Rust integration tests](../tests/test_rust_machine.py),
[Lean semantic regressions](../tests/RustMachineRegressions.lean),
[native auction web tests](../tests/test_auction_web.py), and
[Wasm tests](../tests/test_auction_wasm.mjs). These include broader syntax/task
cases and finite auction sweeps. Passing tests provide execution evidence, not a
universal network theorem. This documentation change does not claim a fresh full
repository validation or fresh native Hax extraction.

## 9. Strengths and limitations

| Strength | Practical benefit |
| --- | --- |
| Small explicit state and effect boundary | A teammate can inspect a trace and identify which side chose an action or supplied a reply |
| Shared scalar object and Rust interpreter | Native nodes and browser demo exercise the protocol instructions instead of a separate JavaScript implementation |
| Checked arithmetic, explicit faults and cancellation | Failure behavior is visible in both the model and native execution |
| Checked lowering and exact claim audits | Compiler representation changes and unsupported proof assumptions can be detected |
| Connection to private-memory and coalition models | Reasoning can include strategic peers, observations and utilities without restricting all peers to honest code |
| Ordinary processes and static WebAssembly | Protocols can execute outside Lean; frontend-only demos need no server |

| Limitation | Consequence / work needed when it matters |
| --- | --- |
| Restricted Rust and scalar effect ABI | Refactor into supported constructs or extend extraction and proofs; no arbitrary crate compilation |
| Trusted source export/layout and native compilation | End-to-end Rust-language correctness remains an open obligation |
| Unproved initialization, scheduler and adapter | Prove concrete conformance before claiming whole-deployment verification |
| Cooperative execution | Insert meaningful yields or redesign/prove scheduling where local loops may starve peers |
| Development transport and volatile queues | Add explicit authentication, persistence/replay semantics and failure models for deployment requirements |
| Finite implementation limits | Prove resource bounds or model exhaustion; mathematical totality does not prevent allocation/stack failures |
| Narrow auction service assumptions | Model network deviations and actual settlement before deriving stronger economic guarantees |
| Separate proof toolchains | Reproduce fingerprints and audits; do not assume proof artifacts from different Lean versions link together |

The supported subset includes safe nongeneric async functions with `u64`
parameters/results, local scalar state, control flow, fixed aggregates, selected
patterns and bounded helper calls. Heap containers, other integer widths, traits,
unsafe/FFI, arbitrary futures and dependencies are rejected. Local borrows must
end before an await; task arguments/results remain scalar. See
[accepted Rust](../rust/README.md#accepted-rust) for the exact supported forms.

Current limits include 65,536 registers/tasks, expression depth 32, aggregate size
256 cells and nesting 16, helper depth 16, and 512 structured commands/control
points per function. Native wire frames are limited to 64 KiB. These are
implementation constraints, not limits inherent in the Dovetail formalism.

## 10. Code map

Paths below are relative to the repository root; each row answers one ownership
question so reviewers can jump directly to the relevant layer.

| Question | File |
| --- | --- |
| Which effect calls may protocol authors write? | [rust/src/lib.rs](../rust/src/lib.rs) |
| Where are Rust types and effect identities resolved? | [rust/src/typed.rs](../rust/src/typed.rs) |
| Where is syntax exported and flattened? | [rust/src/extract.rs](../rust/src/extract.rs) |
| Who orchestrates build/check/recheck and evidence? | [scripts/rust_machine.py](../scripts/rust_machine.py) |
| Where is the local machine mathematically defined? | [RustMachine.lean](../Dovetail/Protocol/RustMachine.lean) |
| Where are structured commands and lowering proved? | [RustSource.lean](../Dovetail/Protocol/RustSource.lean) |
| How does a machine become a Dovetail participant? | [RustMachineProcess.lean](../Dovetail/Protocol/RustMachineProcess.lean) |
| Where do private memory and global laws live? | [Controllers.lean](../Dovetail/Controllers.lean), [ControllerRefinement.lean](../Dovetail/Protocol/ControllerRefinement.lean) |
| Which Rust code actually executes instructions and tasks? | [runtime.rs](../rust/src/runtime.rs), [arithmetic.rs](../rust/src/arithmetic.rs) |
| Who supplies queues, permissions, clocks and native transport? | [run_rust_machine.py](../scripts/run_rust_machine.py) |
| Where is native instruction correspondence proved? | [RuntimeProof.lean](../rust/verification/RuntimeProof.lean), [check_rust_runtime.py](../scripts/check_rust_runtime.py) |
| Which source/proof/test should a new teammate run first? | [receive_increment.rs](../rust/examples/receive_increment.rs), [claims](../rust/examples/receive_increment-claims.json), [test](../tests/test_rust_channel_walkthrough.py) |
| Where do the browser scheduler and presentation live? | [Wasm adapter](../rust/wasm/src/lib.rs), [auction UI](../rust/web/auction.js), [site builder](../scripts/build_auction_site.py) |

## 11. Contract for LLM-assisted work

Use these rules when generating code, proofs, reviews or team summaries:

1. **Name the layer.** Distinguish original Rust, exported structured commands,
   scalar instructions, native interpreter, executor, adapter and arena.
2. **Quote the proposition's scope.** State initial state, permitted inputs,
   quantifiers, arithmetic bounds, service assumptions and any fuel bound.
3. **Keep machine inputs explicit.** A reply is an environment input, not evidence
   of authenticated delivery. A tick is not necessarily elapsed wall time.
4. **Do not promote correspondence into correctness.** Lowering preserves a
   program's behavior, including bugs. Prove the desired protocol property too.
5. **Do not promote tests into universal claims.** The receive theorem is universal
   under its input premise; native runs cover selected values. Auction enumeration
   covers its finite bid domain, not arbitrary network adversaries.
6. **Preserve open boundaries.** Never describe `runtime_correspondence: not-proved`
   as verified deployment. Native interpreter evidence excludes executor and
   transport. Wasm has its own unproved realization boundary.
7. **Maintain examples together.** If the source changes register allocation or
   instructions, update the claims and this trace, then rerun the proof-enabled
   walkthrough. Keep generated proof bundles out of the source tree unless they
   are intentionally retained evidence with fingerprints.
8. **Use the reference accurately.** The PDF's nonblocking capability channels and
   combinatorial auction are distinct from this broker and scalar auction.

A safe description is: “The compiler exports a restricted Rust protocol to a
machine, checks its structured lowering and stated model properties, and runs the
object with a Rust interpreter. Separate evidence covers instruction execution;
source extraction and the deployed environment still require trust or further proofs.”
