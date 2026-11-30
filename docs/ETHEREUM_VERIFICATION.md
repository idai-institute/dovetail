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

Progress also requires a separate sufficient-gas execution argument and eventual
transaction inclusion. The cooperative state-machine theorem supplies neither.

## Existing deployment evidence

The `ethereum-ballot-v1` profile checks the Solidity assertions using the pinned
SMTChecker and solver, exercises the compiled bytecode on a local EVM, and
compares the deployed creation/runtime bytes and configuration through RPC.
These remain distinct from the registry model's Lean proofs. In particular,
passing the model audit does not establish that Solidity or bytecode implements
that model. RPC integrity and Ethereum consensus/finality remain explicit
assumptions, even when exact bytecode has a formal correctness proof.
