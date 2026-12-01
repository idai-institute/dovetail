# Ethereum bytecode proofs

This separate Lake package pins Lean 4.35.0, Blanc and its Jaune EVM semantics.
The main Dovetail package stays on its existing toolchain. The `BallotModel`
library imports the same model sources from the parent directory; there is no
hand-maintained second copy of the specification.

The target is the exact `UnanimousBallot.sol` runtime compiled with solc 0.8.39,
optimizer runs 200, Paris instructions and no metadata trailer. The runtime has
1,634 bytes; its constructor has 2,459 bytes plus five 32-byte ABI arguments.
`artifacts/manifest.json` records its SHA-256, creation bytes, ABI,
source digest, compiler settings and storage layout.

## Evidence boundaries

- `Ballot/Cert.lean` describes a structured instruction program recovered from the
  bytes. Generating it establishes no theorem.
- `Ballot/Check.lean` asks Lean's kernel to check the recovered program against
  the bytes. `Ballot/Jumps.lean` checks the jump destinations.
- `Ballot/Lift.lean` connects successful Jaune executions to that program and
  connects gas-exact program runs back to Jaune executions. The reverse theorem
  takes an execution as a premise; it is not a sufficient-gas theorem.
- `Ballot/Entry.lean` extracts the entry guard's nonpayable property.
- `Ballot/Dispatch.lean` and `Ballot/Decoder.lean` connect successful public
  `attest` calls to the internal authorization check, including canonical uint8
  decoding. `Ballot/ResultGuard.lean` proves the internal result-input guard.
- `Ballot/Marks.lean` proves the persistent effects of all three signer segments.
  `Ballot/Packed.lean` and `Ballot/StorageBridge.lean` connect each conditional
  flag write to the model's packed storage, preserving every other slot.
- `Ballot/Refinement.lean` proves `attestation_refinement : AttestationRefinement`:
  successful canonical attest calls implement the model's complete storage update.
- `Ballot/Arbitrary.lean` extends that result to arbitrary calldata and proves
  that every other successful selector preserves persistent state.
- `Ballot/Settlement.lean` connects actual `processMessage` execution to the
  model, including entry transfers and failed-frame rollback.
- `Ballot/Trace.lean` composes those messages into traces and derives the tally
  guarantee when one account signs only independently certified tallies. The
  trace requires the exact code, supported forks and storage-preserving ambient
  activity and represented storage.
- `Ballot/Creation/Refinement.lean` checks the exact constructor input, ABI
  decoding, guard paths, four storage writes and runtime return. Appending
  the approved ABI arguments preserves the checked executable prefix and jumps.
  `Ballot/Creation/Settlement.lean` proves that clean actual CREATE settlement
  installs that runtime with the complete empty-registry representation.
- `Ballot/Getters.lean` proves all eleven getters' complete public-call return
  values, including the computed finalization flag, and state preservation.
- `Ballot/ForwardRuntime.lean` proves accepted-call progress with 1,000,000 frame
  gas and at most 1 MiB of calldata, including storage-write gas sentries.
- `Ballot/Events.lean` proves exact event topics, data, emitting address and order
  for arbitrary successful attestation calldata, without a minimum-gas premise.
  `Ballot/OtherLogs.lean` covers getters and constructor execution.
- `Ballot/MessageEvents.lean` connects logs to actual transaction output, including
  failed-call log removal, for zero-value ordinary non-creation transactions with
  exact installed code and without authorization-list changes. `Ballot/Creation/Events.lean` proves that clean
  CREATE settlement emits no deployment logs.
- `Ballot/Transaction.lean` proves registry-state correspondence through actual
  transaction messages, including Amsterdam preparation and failed-call rollback.
  `Ballot/TransactionTrace.lean` composes those transactions into the model history
  and conditional certified-tally guarantee. These require zero value, exact
  installed code, no authorization changes and storage-preserving ambient activity.
- `StorageSteps.lean`, `StorageForward.lean` and `StorageGas.lean` retain Amsterdam's
  actual block-access tracking and state-gas meter. Progress carries write credits
  through every continuation and bounds execution cost plus state-gas spill.
- `Audit.lean` audits the actual dependency bodies of every imported first-party
  declaration; only the three standard Lean logical axioms are allowed.
- `Ballot/Specification.lean` defines the required storage refinement and
  successful-execution propositions. A proposition definition is not a proof.

The storage, getter, event and accepted-call progress obligations are proved on
Prague, Osaka, BPO1, BPO2 and Amsterdam. Constructor correctness is conditional on clean
successful deployment; no constructor gas bound or transaction inclusion proof
is claimed. The 1,000,000-gas bound applies inside the contract frame, after
transaction intrinsic costs. It must not be interpreted as a transaction gas limit.
The existing `ethereum-ballot-v1` approval and deployment policy is unchanged;
a standalone proof receipt does not authorize deployment. The separate
`ethereum-ballot-v2` profile requires this checker during every local release
build and deploys the exact proved artifacts. Its transaction gates bind the
covered fork and enforce the proved attestation gas budget plus intrinsic costs.
See [the strict deployment profile](../docs/ETHEREUM_VERIFICATION.md#strict-deployment-profile).

## Reproduce artifacts

From the repository root, use a clean checkout at the Blanc revision pinned in
`lakefile.lean` and either pinned Linux solc binary:

```sh
python3 ethereum/generate.py --solc /path/to/solc --blanc /path/to/blanc --check
```

Omit `--check` to regenerate the committed inputs. The generator checks the
compiler and generator identities, compiles the first-party contract and refuses
a runtime or creation digest different from the current proof targets. The compiler and
Python generator are not part of the logical argument: the Lean certificate
checker checks the resulting literal bytes independently.

## Check proofs

On the shared Linux development host, run one invocation at a time:

```sh
cd ethereum
python3 ../scripts/resource_limited_run.py -- lake build
```

This obeys the repository's 2 GiB process-tree limit. Do not raise the limit or
retry without the limiter after a resource failure. Initial dependency builds
can take substantially longer than subsequent checks.

The proofs cover Jaune's Prague, Osaka, BPO1, BPO2 and Amsterdam fork
rules. This is distinct from solc's Paris instruction
target. The EVM specification, selected fork rules, Lean kernel and standard logical
axioms are explicit foundations. A proof over this specification does not prove
that an RPC response is authentic or that an Ethereum node implements the
specification. Chain identity, code identity and finality checks remain required.

## Independent replay

```sh
cd ethereum
python3 ../scripts/resource_limited_run.py -- python3 check.py --report /tmp/ethereum-proof.json
```

Use a fresh report path. The checker inventories the actual compiled dependency
graph, freezes independent copies of its modules, and rechecks each module in
dependency order. Kernel replay and the axiom walk run in separate processes;
this avoids retaining two imported environments in one process. It also checks
that the compiled runtime and constructor literals equal their respective
artifact files. It compares twenty expected theorem types and their complete in-scope semantic dependency
closure with `artifacts/claims.json`. This binds definitions, inductive
constructors and recursors as well as theorem names: a valid proof of a
redefined specification must fail. Theorem proof bodies may change while their
statements remain fixed; they still require kernel replay and an axiom audit.
Source or compiled-artifact changes during the check invalidate the report.

The claim manifest is an input requiring review, not evidence generated by a
normal check. After a deliberate specification change, produce a candidate at
a fresh path and review its changes with the source:

```sh
python3 ../scripts/resource_limited_run.py -- python3 check.py --propose-claims /tmp/ethereum-claims-candidate.json
```

This command does not overwrite the committed manifest or issue a proof report.
The ordinary checker never updates its own expected claims.

A successful v4 report has `status: verified` and
`complete_registry_refinement: true`, scoped to its exact covered-fork list. It
also records the proved attestation frame-gas and calldata bounds and explicitly
sets `constructor_progress_proved: false`. Individual `--single` results trust their
imports and require a separate axiom walk; neither is a complete-graph result.
The wrapper supplies those checks. Lean and Mathlib remain trusted foundations.
The target modules' initializers are not executed during independent replay.

The harness's negative tests run without invoking Lean:

```sh
python3 -m pytest -q ethereum/tests
```

## Dependency licenses

[Blanc](https://github.com/skbaek/blanc) and
[Jaune](https://github.com/skbaek/jaune) are MIT-licensed, copyright skbaek
(2024 and 2025 respectively). They are pinned dependencies, not vendored source.
Their license notices are retained in their checkouts. Generated instruction
certificates describe this repository's Solidity artifact. The independent
replay traversal's Lean attribution and Apache-2.0 notice remain in
`Dovetail/Protocol/KernelReplay.lean` and `LICENSES/Lean-Apache-2.0.txt`.

After building, the native rejection tests require an explicit bounded invocation:

```sh
DOVETAIL_EVM_CHECKS=1 python3 scripts/resource_limited_run.py -- python3 -m pytest -q ethereum/tests/test_native.py
```

Run that command from the repository root. It checks exact runtime and constructor binding and
rejects altered bytes, extra axioms and an intentionally forged stored proof.
