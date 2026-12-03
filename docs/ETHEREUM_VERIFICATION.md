# Ethereum verification boundaries

Dovetail separates the public-ballot protocol, the Ethereum registry, the EVM
implementation, and the observation of a deployed contract. Evidence for one
layer does not establish the next layer.

## Registry model

`Dovetail/Ethereum/Ballot.lean` specifies the fixed-membership registry. Words,
addresses and choices have their Ethereum widths. Constructor validity covers
nonzero specification and addresses, distinct participants, two to sixteen
choices, and the allowed chain IDs. An attestation must come from a registered
account, carry no value, run in a writable frame, name a nonzero root and an
in-range choice, and agree with an already locked result.

The state machine treats a rejected call as no persistent change and no emitted
events. Its `events` function specifies the `Attested` and `Finalized` events.
It does not specify gas, ABI decoding, revert payloads or EVM execution. Those
belong to the bytecode refinement layer.

| Declaration | Claim |
| --- | --- |
| `initialize_valid` | Constructor acceptance matches the parameter predicate. |
| `step_new_signer` | A newly set flag requires a successful call by its configured account. |
| `run_locked` | Once nonzero, the root and choice survive every later call sequence. |
| `run_finalized` | Finalization cannot be undone by later calls. |
| `signer_provenance` | Every set flag from an empty registry has a matching caller and result in the trace. |
| `withholding_prevents_finalization` | An absent account prevents finalization. |
| `cooperating_finalizes` | Three matching, valid calls by the configured accounts finalize. |
| `finalized_event` | Finalized is emitted only when a successful call first completes the roster. |
| `finalized_policy` | A finalized result satisfies any policy enforced by one registered account. |

All declarations above are in `Dovetail.Ethereum.Ballot`. The production umbrella
imports the module and the normal Dovetail axiom audit covers it.

`Dovetail/Ethereum/BallotStorage.lean` defines the six occupied Solidity storage
slots and proves that packing preserves the third participant, choice count,
winning choice and three signer flags. These representation lemmas do not
assume any EVM execution theorem.

## Off-chain composition

`Dovetail/Ethereum/BallotComposition.lean` proves `finalized_tally`. If one
registered account only attests roots and choices that pass the public-ballot
tally, finalization selects an in-range maximal choice with the specified
lowest-index tie break. The theorem uses the existing universal tally proofs.

The account policy is an explicit hypothesis. Connecting it to a running node
requires certificate authentication, session/contract binding, control of the
registered Ethereum key, and the behavior of that node's verifier and adapter.
The registry does not check Ed25519 signatures, inspect ballots, or recompute
the tally. The model admits three colluding accounts finalizing a fabricated
result. `tests/EthereumBallotRegressions.lean` includes this witness and the
malicious-first-attestation blocking case.

Progress requires both sufficient frame gas and eventual transaction inclusion.
The bytecode backend below proves the first; inclusion remains an assumption.

## Existing deployment evidence

The `ethereum-ballot-v1` profile checks the Solidity assertions using the pinned
SMTChecker and solver, exercises the compiled bytecode on a local EVM, and
compares the deployed creation/runtime bytes and configuration through RPC.
These remain distinct from the registry model's Lean proofs. In particular,
passing the model audit does not establish that Solidity or bytecode implements
that model. RPC integrity and Ethereum consensus/finality remain explicit
assumptions, even when exact bytecode has a formal correctness proof.

## Exact bytecode proof backend

The separate `ethereum/` Lake package pins Lean 4.35.0, Blanc and Jaune; the main
library keeps its existing toolchain. Its generated lift certificate is checked
against the exact 1,634-byte optimized runtime by kernel reduction. The proved
properties include complete storage refinement for successful attest calls with
arbitrary calldata: caller authorization, nonpayability, static-mode rejection,
result checks, root locking and all three signer updates. Other successful
selectors preserve persistent state. Actual EVM message processing refines the
model through value transfer and failed-frame rollback, and finite message
traces inherit the model's voting guarantee when one participant signs only
independently certified tallies. These proofs cover Prague, Osaka, BPO1, BPO2 and Amsterdam.

The exact constructor plus its approved five-word ABI input now has an
initialization proof: successful execution stores the configuration and empty
registry, and clean CREATE settlement installs the proved runtime. Every public
getter returns the exact model value, including the derived finalization flag.
These are proofs of actual instruction execution and settlement, not checks of
Solidity assertions alone.

The backend now also proves exact event correspondence and accepted-call
progress. `attestation_progress_bounded` guarantees a successful execution from
a represented state for every accepted canonical call with at most 1 MiB of
calldata and at least **1,000,000 frame gas**. It implies the original
`AttestationProgress` obligation. Frame gas excludes transaction intrinsic
costs; the transaction gas limit must cover both.

`arbitrary_attestation_events` covers arbitrary successful calldata with the
attest selector and any gas allowance: exactly one `Attested`, followed by one
`Finalized` only on the first completion. The address, topics, ABI data and order
match the model. Getters and constructor execution preserve logs; clean CREATE
settlement emits none. `transaction_events` connects the result to committed
transaction output, including removal of failed-call logs, for ordinary calls
with zero value, exact installed code and no authorization-list changes.
`transaction_refinement` connects the prepared transaction path to registry
storage, including rollback. `transaction_trace_refinement` and
`finalized_transaction_tally` compose those actual transaction messages into the
certified tally guarantee. Ambient chain activity must preserve this contract's
storage; account authentication, transaction admission and inclusion remain
outside the proof. Raw logs are distinguished from committed receipt logs.

Constructor correctness remains conditional on clean successful deployment.
There is no constructor progress bound or transaction-inclusion theorem.
Trace composition requires represented storage, exact code, covered forks and
storage-preserving ambient activity. The existing profile's deployment approval
is not changed by a standalone proof check.

The independent checker copies the actual compiled dependency graph to an
immutable snapshot, replays every in-scope module's proof bodies in dependency
order, separately audits its axioms, and binds the checked runtime literal to
the artifact bytes, including the constructor image. It also checks the expected theorem types and their
semantic dependency closure against a separately reviewed manifest, preventing
valid proofs of substituted statements or definitions from receiving evidence.
Changes to sources or compiled artifacts invalidate the report. This extends replay through the pinned Blanc and Jaune dependencies;
Lean and Mathlib remain trusted foundations. See `ethereum/README.md` for
maintainer reproduction commands and pinned artifacts.

## Strict deployment profile

`ethereum-ballot-v2` makes independent bytecode replay a required release axis.
Each node's ordinary `candidate.verify` or `candidate.build` job runs the exact
20-claim checker within the original approved job deadline. A peer's receipt or
an earlier standalone proof receipt cannot replace that local check. The default
wall-clock allowance for a new v2 project is 1,800 seconds; memory remains
2 GiB and CPU remains 200%. Explicit operator limits are preserved.

This profile deploys the pinned, proved creation/runtime bytes directly. It does
not require trusting solc or the SMT solver to establish their behavior. The
separate reproducibility check connects the checked artifacts to the committed
Solidity source; there is no general verified Solidity compiler theorem.
Off-chain compilation/adapters, Lean and its recorded foundations, the EVM
semantics and implementation, signing policy, RPC integrity and chain finality
remain explicit assumptions.

The strict profile accepts fresh local Ethereum chains (31337) and Sepolia
(11155111). The approved `fork` is `prague`, `osaka`, `bpo1`, `bpo2` or
`amsterdam`; new projects default to Amsterdam. For local chains, Dovetail checks
the node's reported fork and refuses upstream state forks. The local administrator
is trusted not to impersonate signers, edit contract state or rewrite history.

For Sepolia, Dovetail checks the pinned genesis hash, a recent RPC head and the
[current official Geth fork schedule](https://github.com/ethereum/go-ethereum/blob/master/params/chainspecs/sepolia.json).
Historical activations must match the reviewed schedule; unreviewed block-based
upgrades are rejected. The deployment block must also use the approved fork. Any newly active
upgrade outside the installed proof scope fails closed, including when a lagging
RPC reports a block before the upgrade. Schedule retrieval must succeed at each
gate. This depends on HTTPS, the official schedule, local clock and RPC integrity;
it is not a light-client proof. The default v2 endpoint is Tenderly's public
Sepolia gateway because it serves the genesis block required by this check.
[EIP-7773](https://eips.ethereum.org/EIPS/eip-7773#activation) records Sepolia's
Glamsterdam activation on October 6, 2026.

Release evidence binds the exact bytecode, expected claim manifest and proof
report. Transaction plans additionally bind that local proof artifact and the
approved fork. Planning, approval and submission all recheck the release and
fork. For attestations they enforce at least 1,000,000 frame gas plus intrinsic
calldata costs, and the selected fork's transaction floor. Legacy covered forks
use a 21,000 base and the [EIP-7623 floor](https://eips.ethereum.org/EIPS/eip-7623#specification).
Amsterdam zero-value calls use a conservative 15,000 base under
[EIP-2780](https://eips.ethereum.org/EIPS/eip-2780) and the
[EIP-7976 floor](https://eips.ethereum.org/EIPS/eip-7976) of 64 gas per calldata byte.
The frame proof includes [EIP-8037](https://eips.ethereum.org/EIPS/eip-8037)
state-gas spills and credits; it does not reuse legacy storage pricing. These are zero-value type-2
transactions without authorization/access lists. Creation still uses gas
estimation and requires a successful canonical receipt; no constructor progress
bound is claimed. The default v2 maximum is 5,000,000 gas to accommodate
Amsterdam's higher code-deposit charge; fee caps and explicit approval still apply.

Contract binding checks the exact constructor input against the approved spec,
roster and choice count; successful receipt and confirmations; creation/runtime
identity; all configuration getters; and current runtime code. Contract addresses
in the reserved low-address range are excluded from the strict message boundary.
The shared session anchor uses the claim-manifest identity, not a local replay
report's digest, so independently checked nodes can agree on the same session.

The v1 profile, its digest, assumptions and existing approvals are unchanged.
Selecting v2 creates a different specification requiring all three participants'
explicit approval. The library entry exposes both profiles; select v2 with
`library.instantiate`'s `profile` parameter or directly with `project.create`.

## Agent workflow

Agents can inspect and run the checks through Dovetail's existing JSON tools
(the same tools are available through MCP):

```sh
dovetail call chain.probe --json '{"rpc_url":"https://sepolia.gateway.tenderly.co","chain_id":11155111,"fork":"amsterdam"}'
dovetail call ethereum.assurance --json '{"project":"ballot"}'
dovetail call ethereum.check-proofs --json '{"project":"ballot","idempotency_key":"proof-review-1"}'
dovetail call jobs.show --json '{"job":"job_FROM_PREVIOUS_RESPONSE"}'
dovetail call evidence.show --json '{"project":"ballot"}'
```

`ethereum.check-proofs` uses the approved candidate, source fingerprint, memory,
CPU, wall-time and attempt budgets. It shares the existing proof lock and job
recovery/cancellation machinery. It signs a separate bytecode-proof receipt
containing the report and logs; agents can fetch them with `artifacts.read`.
It does not create a release or overwrite ordinary verification evidence.
`ethereum.assurance` distinguishes available theorem coverage from a current
successful local check and identifies stale evidence after implementation changes.

The v1 verifier replays the registry/composition model and
reports `evm-refinement: not_run` explicitly. The existing testnet profile still
requires its Solidity assertion checks and local EVM regressions and retains
its approved compiler/solver assumptions. Completing a standalone proof job does
not remove those assumptions or change the deployment gate.

For a new strict project, install the pinned Anvil tool through `toolchain.install`,
then start a covered fork through `evm.start` with `{"fork":"prague"}`. Create
`ethereum-ballot-v2` with its returned RPC URL, chain ID 31337, `fork: prague`,
all three public wallet addresses and accepted assumptions. Follow the ordinary
requirements approvals, `candidate.build`, local deployment, `ethereum.plan-deploy`,
confirmation/binding, voting and `ethereum.plan-attest` flow. Every operation stays
within Dovetail's CLI/MCP tools. A separate `ethereum.check-proofs` run is optional;
it is useful for inspecting proof evidence without creating a deployable release.
