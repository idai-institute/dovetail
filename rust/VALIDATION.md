# Rust compiler validation

Checked on 2026-09-22 with Rust `nightly-2026-08-18`, Lean 4.19.0 for Dovetail,
and the separately pinned Lean 4.31 toolchain for native Rust extraction.

- Rust interpreter unit tests passed, covering arithmetic failure,
  short-circuiting, pending receives, cancellation and late replies.
- A fresh Hax/Charon/Aeneas extraction of the actual native arithmetic and
  `runtime::Expr::eval` implementation passed the universal Lean 4.31 proofs.
  They cover every `u64` operand, all 13 operators, every finite expression and
  register slice, bounds failures, enum dispatch, short-circuiting and modeled
  termination. The independent compiled auditor accepted `ExpressionProof.eval_correct`
  with only `propext`, `Classical.choice` and `Quot.sound`.
- All **19 integration test methods passed** with real Lean checking after the
  native enum/arithmetic refactor (477.374 seconds), including aggregate helpers, dynamic aggregate indexing,
  direct async calls, automatic decidable refutation/replay and transport framing.
  They rejected altered control-flow edges, false claims, `sorry`, substituted
  theorem types, forged runtime guarantees and modified source/report contents.
- The new native-runtime auditor separately rejected a deliberately admitted
  expression theorem with `Unexpected axiom: sorryAx`; this negative check used
  only a scratch copy. The checked-in proof and retained positive bundle are complete.
- Requested propositions are elaborated separately from supplied proof code;
  replay checks exact claim types and fixed report guarantees. The two focused
  audit-hardening regressions also passed independently (91.138 seconds).
- All five new production modules compiled. The independent recursive axiom audit
  passed for **1,114 safe declarations**, including private helpers and the pooled
  coalition extension, accepting only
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
- All 244 production modules are explicitly imported by `Dovetail.lean`.
  `docs/ORIGINAL_FORMALIZATION.md` is byte-for-byte unchanged.

The full pre-existing repository validator was started, then stopped while
building the cold Duper native dependency cache. **It did not complete.** The
focused checks above do not replace a successful full validation or a hosted CI
run. Partitioning two large finite Vickrey/auction proofs kept their statements
unchanged and allowed kernel checking within the same memory budget.

All proof invocations used `scripts/resource_limited_run.py`: 2 GiB memory,
no swap and 200% CPU. `UV_USE_IO_URING=0` avoids an observed dependency-import
wait. Routine compiler certificates import the small machine/source semantics;
the heavier global-context bridge and its axiom audit are checked separately.

Evidence directories under `rust/evidence/` are local, generated and ignored by
Git. Current retained snapshots are:

| Evidence directory | Scope |
| --- | --- |
| `runtime-20260922-v1` | Fresh native arithmetic/expression extraction, universal correspondence/termination proofs and independent axiom audit |
| `auction-20260922-v4` | Source/object certificates and all three reporting-game claims proved |
| `searched-20260922-v3` | Automatic positive proof and negative proof of the respective overflow claims |
| `echo-20260922-v3`, `paxos-20260922-v3`, `auction-native-20260922-v1` | Compiled native binaries used for the new TCP runs; these bundles were not proof-checked |
| Sibling `*-tcp.json` files | Concrete TCP transcripts for those snapshots |

Older snapshots intentionally fail replay after compiler/library changes;
regenerate them with the commands in [the guide](README.md). Transcripts belong
outside immutable evidence directories, because replay checks their exact file
inventories. No stale evidence directory is a claim about the current source.

The full accepted compiler plan remains unfinished. Typed source normalization
and the native state machine/executor are still trust boundaries. The extracted
arithmetic/expression proof does not certify JSON decoding, native code generation
or concrete stack/allocation limits. Distributed Paxos agreement
and liveness, unrestricted auction network deviations, physical environment
contracts and deployment assurance remain outstanding; see
[the remaining obligations](README.md#checks-and-remaining-plan).
