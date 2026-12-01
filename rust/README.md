# Executable Rust channel machines — prototype

> **Stale.** This prototype is a retired direction: kept for reference, not developed,
> and not checked in CI (the *Rust and WebAssembly* workflow runs only by hand).
> Do not build new work on it.

This is a partial implementation of the Rust → Dovetail plan, **not the completed
verified Rust compiler**. It compiles a small async Rust fragment into runnable
channel machines and emits Lean certificates for structured-source lowering,
object encoding, traces, and progress preservation. Read the proof boundary below before using the evidence.

Start with the [team guide and checked walkthrough](../docs/RUST_CHANNEL_MACHINE.md)
for the machine state, adapter, mathematical model, examples, tests and tradeoffs.

## Run

### Interactive auction demo

From the Dovetail directory, run:

```sh
python3 scripts/auction_web.py
```

Open the printed URL, normally `http://127.0.0.1:8765`. The launcher compiles
`rust/examples/auction.rs` into a temporary directory with the pinned Rust tools.
Each browser request starts five native Rust processes communicating over
loopback TCP. No Lean build, JavaScript package installation or WebAssembly
toolchain is needed. Use `--port 0` to select a free port. Ctrl+C stops the server
and removes its temporary build.

Set each bidder's private value and submitted bid, or try the truthful, tie,
costly-overbid and invalid-bid scenarios. The UI displays the returned outcome,
computes utilities from the entered private values, and replays the actual
recorded message trace. It also exports the trace as JSON. Private values are
used only by the payoff display; only bids are passed to the Rust nodes.
Bid 4 intentionally exercises the abort path and is outside the proved bid range.

This is a web interface to native execution, not an in-browser Wasm build.
The existing compiled-model theorems remain scoped to their declared service
contract; they do not certify the web server, transport or real payments.

The demo separates the HTTP adapter (`scripts/auction_web.py`), browser assets
(`rust/web/`), and existing protocol runner (`scripts/run_rust_machine.py`). New
demos should reuse the runner and keep presentation outside the protocol code.
Run `python3 tests/test_auction_web.py -v` to build the actual auction and test all
256 valid bid profiles over TCP, abort/deviation scenarios and HTTP boundaries.

### Frontend-only / GitHub Pages

The same UI also has a static WebAssembly backend. It imports the existing Rust
interpreter, embeds a freshly compiled auction object, and runs five machine
states with bounded FIFO queues in the browser. It requires no API server.
This simulates communication; it does not use TCP or isolate network parties.
The Wasm adapter and 32-bit target are outside the native extraction proof.

```sh
rustup target add wasm32-unknown-unknown --toolchain nightly-2026-08-18
python3 scripts/build_auction_site.py --out /tmp/auction-site
node tests/test_auction_wasm.mjs /tmp/auction-site
python3 -m http.server 8080 --bind 127.0.0.1 --directory /tmp/auction-site
```

The output directory must be new. It contains prebuilt HTML, CSS, JavaScript,
`auction.wasm`, the Rust source, model claims, object JSON and a hash manifest.
Copy the complete output into a static site. All asset paths are relative, so
GitHub Pages project paths work. Serve over HTTP/HTTPS rather than `file://`.
No npm, JavaScript framework, Wasm glue generator or external CDN is used.

`rust/web/auction.js` owns presentation; `execution.js` implements native HTTP
execution and `wasm-execution.js` implements static browser execution. The site
builder selects the latter under the same module name. `rust/wasm/` contains
only the browser scheduler, bounded queues and result adapter; protocol
instructions still execute through `dovetail_machine::runtime::step`.

### Command-line execution

From the Dovetail directory, with the pinned Rust nightly, Lean dependencies and
Cargo dependencies installed:

```sh
cargo +nightly-2026-08-18 build --locked --manifest-path rust/Cargo.toml
rust/target/debug/cargo-dovetail build rust/examples/echo.rs --out /tmp/echo-build
python3 scripts/run_rust_machine.py /tmp/echo-build/node rust/examples/echo.json
python3 scripts/run_rust_machine.py /tmp/echo-build/node rust/examples/echo.json --tcp
```

The executable contains the compiled machine object. Separate native Rust node
processes execute the protocol. Lean is not needed at runtime. The Python runner
provides an explicit environment using pipes or loopback TCP: bounded FIFO queues,
connection-bound node identities, permissions, timer replies and seeded test
randomness. This is a development adapter, not a secure Internet transport.

`cargo-dovetail` also works as a Cargo subcommand when its directory is on `PATH`.
It currently locates the verifier relative to this checkout; it is not a relocatable
standalone installation.

On the shared Linux development host, proof checks must use the repository's
resource limiter. Disabling libuv io_uring avoids an observed dependency-import wait:

```sh
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 \
  python3 scripts/rust_machine.py check rust/examples/echo.rs --out /tmp/echo-checked
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 \
  python3 scripts/rust_machine.py recheck /tmp/echo-checked
```

Output directories must be fresh. `build` creates a binary but does not check Lean.
`check` additionally checks source-lowering/encoding/execution theorems and supplied claims.
`recheck` verifies fingerprints, rebuilds the frontend, re-extracts the source,
regenerates the proof text and checks proofs in scratch space without rewriting
the evidence. It requires this checkout at the recorded source/toolchain versions.

For protocol execution examples, substitute `tasks`, `paxos`, or `auction` for
`echo`. The Paxos example is one proposer and three acceptors, waiting for all
three responses, with no restart support. The auction is a four-bidder, one-shot
second-price calculation over bids 0..3 with lower-index tie breaking; an invalid
bid aborts with outcome 16 delivered to every bidder. The Paxos run is still an
execution smoke test, not a distributed agreement/liveness proof.

The auction now has checked claims in `examples/auction-claims.json`. They prove
settlement for **all 256 allowed bid profiles** and use the existing Vickrey
library to derive truthful Nash equilibrium and individual rationality for the
compiled machine's **reporting game**. The explicit service contract supplies
binding authenticated bids and acknowledges outputs. These claims do not cover
arbitrary network timing/silence deviations, native executor correctness or real
payment conservation. Run them with:

```sh
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 \
  python3 scripts/rust_machine.py check rust/examples/auction.rs \
  --claims rust/examples/auction-claims.json --out /tmp/auction-proved
```

## Accepted Rust

Input is a `.rs` file or a simple library crate whose only dependency is this
`dovetail-machine` package. The pinned rustc driver exports HIR expression types,
binding types and resolved effect definitions before coroutine lowering. The
syntax exporter checks these records when producing structured source commands.
Inferred types are checked too: an unannotated `i32` local is rejected rather than
interpreted as `u64`. Install the pinned `rustc-dev` and `llvm-tools` components
to build this driver; `llvm-tools` provides the `libLLVM` library it links against.
The MIR dump is retained as evidence; it is not the extraction input.

The implemented frontend accepts safe, nongeneric `async fn` definitions with
`u64` parameters/results; local `u64`, `usize` and Boolean expressions; local mutation;
`if`, `while`, `loop`, unlabelled `break`/`continue`, returns, and awaited fully
qualified `dovetail_machine` effects. Overflow checking is enabled and modeled.
Logical operators preserve short-circuit evaluation. State may also contain
nongeneric plain records, tuples, fixed arrays, enums, `Option` and `Result` with
scalar/aggregate payloads. Enum and record patterns, tuple patterns, wildcards,
binding patterns and pure guards are supported in scalar and aggregate `match` expressions.
Aggregate assignment snapshots its operands before writing destinations.

Fixed arrays also support dynamic reads and writes of scalar and aggregate elements, with a checked fault
for an out-of-range index. Dynamic reads must be separate expressions, and dynamic
writes evaluate the right side before checking the destination, as Rust requires.
The pinned exporter checks a 64-bit target; casts between u64 and usize preserve
that width. `buffer.rs` demonstrates a bounded buffer and its failure paths.
Local references may borrow statically selected places, including mutable
field/array borrows, but must leave their lexical block before
an await. References cannot be stored in aggregates or reassigned. Nongeneric pure helpers accept and return owned scalars and aggregates, including
records and enums. Local async helpers with scalar arguments and results may be
directly awaited; their effects preserve the caller's continuation. Helpers must
return their final expression, cannot recurse, and permit at most 16 nested calls.
`records.rs`, `messages.rs` and `tasks.rs` exercise these features.

Functions execute local computation cooperatively until an effect, return or
fault. An infinite local loop may starve other tasks in the same node; it is not
silently cut off or treated as termination. Other node processes remain separate.

Heap containers, other integer widths, aggregate task arguments/results,
indirect async calls, early returns from called helpers, other casts, macros, attributes, shadowing,
unsafe code, FFI, custom futures/destructors, traits and additional dependencies
are currently rejected. Task arguments/results remain scalar.
These restrictions still exclude some features in the intended v1 plan.

| Effect | Current interpretation |
| --- | --- |
| `send(channel, value)` | Wait for bounded FIFO admission; completion returns zero |
| `recv(channel)` | Wait for one scalar message |
| `recv_until(channel, deadline)` | Receive or fault with timeout; a queued message wins at the broker's current clock |
| `sleep_until(deadline)` | Wait until the environment reports the deadline reached |
| `sample(bound)` | Environment supplies a draw; the test broker supplies seeded PRNG draws in range |
| `spawn(function, value)` | Create a same-principal child with one u64 argument |
| `join(task)` | Parent waits for child completion; a child fault/cancellation propagates |
| `cancel(task)` | Parent requests cancellation; pending effects can be cancelled, completed effects remain |
| `yield_now()` | Explicit local scheduling opportunity |
| `emit(value)` | Explicit public output event |
| `service(port, argument)` | External contract boundary; the supplied broker rejects all unconfigured services |

Machine faults: 1 arithmetic/register fault, 2 invalid instruction, 3 unexpected
reply, 4 task capacity, 5 cancelled join, 6 denied capability, 7 timeout, 8 unavailable
service. The native executor has a documented limit of 65,536 tasks/registers and
64 KiB transport frames. The frontend rejects more than 65,536 registers and
expression nesting beyond 32. Aggregates have at most 256 cells, nesting at most
16, and functions at most 512 structured commands/control points. The latter
bounds duplication in the current explicit continuation certificates; lifting it
requires interned proof data. Dynamic task exhaustion remains a runtime fault.

Task identity and a monotonically increasing request sequence prevent a late
transport reply from resuming a different pending operation. Cancellation does
not undo an already admitted send. Inputs, task frames and message queues remain
ordinary runtime data; no proof objects are needed by deployed nodes.

## Exactly what Lean checks

`Dovetail.Protocol.RustMachine` defines expression evaluation, instruction
execution, waiting, replies, deferred cancellation, faults and absorbing returns.
It proves:

1. Instruction encoding decodes to the original machine instructions.
2. An accepted object certificate implies equal steps and executions for **every
   machine state and finite input sequence**, not merely tested traces.
3. `Dovetail.Protocol.RustSource` gives structured commands a separate operational
   semantics using continuations. Its finite translation validator checks every
   generated control-flow edge and the initial continuation. An accepted
   certificate implies step, execution and full observation-trace correspondence
   for all inputs. It also preserves eventual observable predicates on **infinite
   input schedules**, including schedules that stall forever. This does not assume
   that the environment is fair or that either program necessarily terminates.
4. The separate `Dovetail.Protocol.RustMachineProcess` bridge proves that object
   and source machines define equal Dovetail `Process` values for every
   initialization function. Their interpretation therefore agrees in the same
   Dovetail context. This does not establish that a runtime adapter realizes that
   context or that arbitrary concrete deviations expose only the modeled views.
5. `context_correspondence` uses `ControllerRefinement` to lift structured-source
   lowering through complete multi-node Dovetail runs. It preserves global
   execution distributions under arbitrary history-dependent environments and
   activations, with identical declared input/output maps and observations.
   The proof changes private memory representation without changing the arena.
6. `deviation_correspondence` preserves those laws when any selected participants
   instead execute arbitrary private-memory controllers. Their permitted views,
   own memory and full history laws agree. `deviation_payoff` preserves expected
   utilities with explicit summability, and `controller_execution_map` maps
   supported infinite paths with their full histories intact. History-based
   fairness and temporal premises are therefore preserved as well. This covers
   unilateral and independent multi-player deviations.
7. `coalition_correspondence` covers a pooled coalition with arbitrary shared
   memory and correlated joint actions alongside stateful honest controllers.
   It preserves full history and attacker-memory laws. The associated
   `coalition_controller_execution_map` preserves supported infinite paths.
   Coalition moves receive only their own types, permitted views and memory;
   selected honest controllers do not determine their actions. The physical
   realization of the arena still requires a separate proof.

The source machine and separately emitted object are included in generated Lean
definitions. Every function gets its own kernel-checked equality certificate.
Requested propositions and machine definitions are elaborated in `Statements.lean`
before supplied proof text in `Generated.lean`. A compiled auditor imports the
result with extensions disabled, checks the exact certificate and claim types,
and rejects axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.
`sorry`, substituted claim types and native decision axioms are not accepted evidence.
Replay also rejects edited report fields that overstate the verifier's guarantees.

Rust-to-structured-source export uses `syn` with pinned rustc HIR type and
resolution evidence and remains trusted, including aggregate layouts, pattern
export and pure-helper expansion. Subsequent control-flow/await lowering
is **translation-validated by Lean**; changing a branch or its continuation causes
certificate rejection even when opcode encoding remains valid. The native Rust
interpreter now has a separate, extraction-based correspondence proof for valid
decoded code and representable states (see below). The task executor, transport,
code generation and source export remain proof boundaries. Ordinary compiler
bundles do not run or incorporate that separate extraction check. Reports include these
boundaries and retain the source, MIR, machine JSON, object JSON, generated Rust,
generated Lean, logs, tool versions and input fingerprints.

Additional claims are explicit Lean propositions in a JSON list passed with
`--claims path.json`, for example:

```json
[{"name": "no-input-is-not-a-receive",
  "statement": "∀ (s : State) (r : Request) (d n : Nat), s.status = .waiting r d n → step Generated.echoSource s .tick = s",
  "proof": "by intro s r d n h; exact waiting_tick _ s r d n h"}]
```

Generated instruction definitions use names such as `Generated.echoSource`.
Handwritten claim files are separate from regenerated artifacts. A successful
`proved` report concerns **these Lean statements and the exported machine**.
Claims without proof text are searched with kernel-checked decision procedures,
first for the proposition and then separately for its negation. Both directions
must actually compile and pass the axiom audit before their respective result is
reported; a failed positive search alone remains `unknown`. This handles closed
finite/decidable claims, not arbitrary Rust verification or automatic discovery
of unbounded invariants. Search records and the original request are retained.
To provide a specific proof that a claim is false, use `"refutation": "by ..."` instead of `"proof"`; Lean
checks the negated statement, and the report and subsequent replay both say
`refuted`. Failed proof search still produces `unknown`. A finite execution
counterexample can be supplied within that refutation proof. Refuted checks exit
nonzero so CI does not treat the original requirement as satisfied.

A claim bundle may use `{"imports": ["Dovetail.Examples.RustAuction"], "claims": [...]}`
to import checked-in supporting theories. Imports are rebuilt, fingerprinted and
replayed along with the claims.

This is a trusted-local-input developer tool. Supplied Lean proof text can execute
metaprograms during compilation; the isolated axiom audit is not an OS sandbox.

## Checks and remaining plan

The native arithmetic kernel in `src/arithmetic.rs` is shared with the real
interpreter. `verification/ArithmeticProof.lean` proves that its fresh
Hax/Charon/Aeneas extraction agrees with `RustMachine.evalBinary` for all 13
operations and **every pair of `u64` operands**, including arithmetic failures.
`verification/ExpressionProof.lean` proves the extracted `runtime::Expr::eval`
terminates and agrees with `RustMachine.Expr.eval` for every finite expression
and register slice, including register bounds and short-circuiting. Operators
are a closed Rust enum; JSON retains the original operator names, and unknown
names are rejected during decoding. Enum-to-arithmetic dispatch is proved too.
`verification/ArgumentsProof.lean` proves operand-list evaluation, including
termination and bounds/fault behavior. `verification/RuntimeProof.lean` proves
all 15 instruction opcodes, register writes, waiting/replies, cancellation and
terminal states agree with `RustMachine.step`. It then proves agreement for
every finite sequence of interpreter calls. The premises require successfully
decoded object code and a state representable by the model; state erasure rejects
unknown request effect codes instead of inventing an interpretation. Successful
steps preserve state representability. The finite-call composition is a Lean
definition over the extracted `runtime::step`, not a proof of the native task loop.
The bridges use a byte-identical copy of `RustMachine.lean` under Lean 4.31,
as required by the pinned Aeneas release; it does not compose `.olean` files
across Lean versions. Rust extraction, the standard-library models and native
code generation remain trusted. JSON decoding, task initialization, concrete
stack/allocation limits, scheduling and transport remain outside these theorems.

With the pinned Linux x86_64 Hax tools and clean Lean dependency checkouts
installed, re-extract and independently audit the proof in a fresh directory:

```sh
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 \
  python3 scripts/check_rust_runtime.py --tools ../.rmverify/rust-tools \
  --out /tmp/runtime-interpreter-checked
```

The checker pins executable checksums, dependency revisions and source hashes.
It requires cargo-hax 0.4.0, Charon `nightly-2026.09.02`, Aeneas
`nightly-2026.09.03-6852e64`, Lean 4.31 and the dependency revisions in
`verification/lake-manifest.json`; it does not download or install them.
Its report records `interpreter_correspondence: proved` and retains
`runtime_correspondence: not-proved`. This separate toolchain
check currently runs locally; the regular CI suite does not install Hax.

```sh
cargo +nightly-2026-08-18 test --locked --offline --manifest-path rust/Cargo.toml --lib --bins
python3 tests/test_rust_machine.py -v
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 \
  lake env lean tests/RustMachineRegressions.lean
python3 scripts/resource_limited_run.py -- env UV_USE_IO_URING=0 DOVETAIL_RUST_LEAN=1 \
  python3 tests/test_rust_machine.py -v
```

The full accepted plan is unfinished. Required remaining work is:

- Replace the remaining trusted syntax-to-structured-source exporter with a
  complete typed Rust export, including memory layouts. The structured-source
  control-flow/await lowering is now checked, with traces and progress preserved.
- Complete the remaining data/function subset: other integer widths, bounded
  heap buffers, aggregate async calls and broader borrowing.
- Prove native backend/executor correspondence, including readiness, cancellation,
  task allocation and explicit resource failures. Arithmetic, expressions and
  instruction transitions are proved; the complete task executor is not.
- Connect native communication, scheduler observations and all permitted deviations
  to a concrete Dovetail arena. Semantic deviation, history-based progress and
  payoff preservation are proved for a fixed arena; physical realization is not.
- Connect distributed Paxos agreement/liveness and full auction network-deviation
  and conservation proofs. The compiled auction reporting game is now connected.
  Complete deployment assurance packages and general counterexample-witness
  search; automatic decidable refutations and explicit refutations are implemented.

Do not promote the checked source lowering or auction reporting-game equilibrium
to whole-Rust, native-runtime, distributed-consensus or unrestricted-network
verification claims before discharging those obligations.
