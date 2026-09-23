# Rust compiler validation

Checked on 2026-09-22–23 with Rust `nightly-2026-08-18`, Lean 4.19.0 for Dovetail,
and the separately pinned Lean 4.31 toolchain for native Rust extraction.

The web demo added on September 23 passed four integration tests in 7.955 seconds:
all 256 valid bid profiles executed in five native Rust processes over loopback
TCP, plus an unprofitable overbid, invalid-bid abort, HTTP input/origin boundaries
and static-asset routing. JavaScript syntax checking passed. Browser automation
was unavailable in this session, so visual rendering and browser interaction
were not verified. These execution tests do not add a theorem about the web UI.

The frontend-only Wasm build additionally passed 625 executions (all bids 0–4),
including all 256 valid profiles and 369 invalid-bid aborts. Its actual JavaScript
adapter passed validation and repeated-call tests. The generated Wasm module has
no host imports; shipped file hashes and relative asset paths were checked.
The native web suite passed again after separating the execution adapters
(7.295 seconds). The Wasm adapter, scheduler and 32-bit compilation remain outside
the existing native correspondence proof.

- Rust interpreter unit tests passed, covering arithmetic failure,
  short-circuiting, pending receives, cancellation, late replies and malformed operands.
- A fresh Hax/Charon/Aeneas extraction of the actual native arithmetic,
  expression evaluator and `runtime::step` passed the universal Lean 4.31 proofs.
  They cover every `u64` operand, all 13 operators, finite expressions and operand
  lists, all 15 instruction opcodes, and finite interpreter-call sequences for
  decoded code and representable states. The independent compiled auditor accepted
  `ExpressionProof.eval_correct`, `RuntimeProof.step_success` and
  `RuntimeProof.run_correct` with only `propext`, `Classical.choice` and `Quot.sound`.
  The retained bundle's source hashes were rechecked on September 23.
- All **19 integration test methods passed** with real Lean checking on the
  rebased branch (469.567 seconds), including aggregate helpers, dynamic aggregate
  indexing, direct async calls, automatic decidable refutation/replay and transport
  framing. They rejected altered control-flow edges, false claims, `sorry`,
  substituted theorem types, forged runtime guarantees and modified source/report
  contents.
- The native-runtime auditor separately rejected a deliberately admitted
  finite-execution theorem with `Unexpected axiom: sorryAx`; this negative check
  used only a scratch copy. The checked-in proof and positive bundle are complete.
- Requested propositions are elaborated separately from supplied proof code;
  replay checks exact claim types and fixed report guarantees. The two focused
  audit-hardening regressions also passed independently (91.138 seconds).
- All five new production modules compiled. The independent recursive axiom audit
  passed for **1,904 safe declarations** in the imported production modules and
  their Dovetail dependencies. The Rust semantic regression audit separately passed
  for **1,114 declarations**, including the pooled coalition extension, accepting only
  `propext`, `Classical.choice` and `Quot.sound`.
- Structured-source lowering preserves steps, finite traces and eventual
  observations on infinite input schedules. Controller refinement preserves
  global laws, arbitrary private-memory deviations and their observations/payoffs
  within the same declared arena, and maps supported infinite executions.
- Pooled coalitions may retain arbitrary shared memory and choose correlated
  joint actions. The new context theorem preserves full histories and attacker
  memory laws alongside stateful honest controllers, and maps infinite paths.
- Compiled auction claims proved settlement for every one of the 256 allowed bid
  profiles, truthful Nash equilibrium and individual rationality in its explicit
  reporting game. A wrong-price implementation was rejected. These are not full
  network-deviation or payment-conservation proofs.
- The current echo, Paxos and auction snapshots ran as separate native Rust processes
  over loopback TCP without faults. Echo and Paxos emitted 42; the five-process
  auction emitted 2 (bidder 0 wins, price 2).
  Invalid bids were also tested: every bidder receives the abort outcome 16.
- All 260 production modules are explicitly imported by `Dovetail.lean`.
  `docs/ORIGINAL_FORMALIZATION.md` is byte-for-byte unchanged.

The full repository validator hit the 2 GiB process-tree memory limit while
building the cold Duper native dependency cache. A sequential staging attempt on
September 23 also hit that cap in `Auto.Embedding.LamPrep`, after completing the
Duper preprocessing, saturation and proof-reconstruction modules. **Full validation
did not complete.** The resource limit was not increased. The focused checks above do not replace a successful full validation or a hosted CI
run. The root validation record and protocol reports retain their upstream
baseline status; they are not fresh full-workflow results for this branch.
Partitioning two large finite Vickrey/auction proofs kept their statements
unchanged and allowed kernel checking within the same memory budget.

All proof invocations used `scripts/resource_limited_run.py`: 2 GiB memory,
no swap and 200% CPU. `UV_USE_IO_URING=0` avoids an observed dependency-import
wait. Routine compiler certificates import the small machine/source semantics;
the heavier global-context bridge and its axiom audit are checked separately.

Evidence directories under `rust/evidence/` are local, generated and ignored by
Git. Current retained snapshots are:

| Evidence directory | Scope |
| --- | --- |
| `runtime-20260922-v3` | Fresh native interpreter extraction, universal correspondence/termination proofs and independent axiom audit |
| `auction-20260922-v5` | Source/object certificates and all three reporting-game claims proved |
| `searched-20260922-v4` | Automatic positive proof and negative proof of the respective overflow claims |
| `echo-20260922-v4`, `paxos-20260922-v4` | Compiled native binaries used for TCP runs; these two bundles were not proof-checked |
| Sibling `*-20260922-final-tcp.json` files | Concrete TCP transcripts, using the checked auction snapshot above |

Older snapshots intentionally fail replay after compiler/library changes;
regenerate them with the commands in [the guide](README.md). Transcripts belong
outside immutable evidence directories, because replay checks their exact file
inventories. No stale evidence directory is a claim about the current source.

The full accepted compiler plan remains unfinished. Typed source normalization
and the native task executor are still trust boundaries. The extracted interpreter
proof does not certify task initialization/scheduling, JSON decoding, native code
generation or concrete stack/allocation limits. Distributed Paxos agreement
and liveness, unrestricted auction network deviations, physical environment
contracts and deployment assurance remain outstanding; see
[the remaining obligations](README.md#checks-and-remaining-plan).
