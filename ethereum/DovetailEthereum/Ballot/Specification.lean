import DovetailEthereum.StorageSteps
import Dovetail.Ethereum.BallotStorage
import DovetailEthereum.Ballot.Cert
import Blanc.HistoricalFork

/-! Fixed proof obligations for the exact ballot artifact. These propositions
are requirements, not certificates that their implementations satisfy them. -/

namespace DovetailEthereum.Ballot

open Jaune

/-- The model's storage representation holds at every slot of the current account. -/
def Represents (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (environment : Sevm) (machine : Devm) : Prop :=
  ∀ slot : B256, machine.getStorVal environment.currentTarget slot =
    (Dovetail.Ethereum.Ballot.storage config state slot.toNat).toB256

/-- Canonical ABI input for attest(bytes32,uint8), with optional trailing bytes. -/
def calldata (call : Dovetail.Ethereum.Ballot.Attestation) (suffix : Bytes := []) : Bytes :=
  [0xd1, 0x14, 0x34, 0x50] ++ call.root.val.toB256.toBytes ++
    call.choice.val.toB256.toBytes ++ suffix

/-- Connect abstract call fields to the actual EVM frame, including static mode. -/
def CallInput (environment : Sevm) (call : Dovetail.Ethereum.Ballot.Attestation) : Prop :=
  environment.code = code ∧
  environment.caller.toB256 = call.sender.val.toB256 ∧
  environment.value = call.value.val.toB256 ∧
  (!environment.isStatic) = call.writable ∧
  ∃ suffix, environment.data = calldata call suffix

/-- Fresh frame-local state; persistent account state and access lists remain arbitrary. -/
def FrameStart (machine : Devm) : Prop :=
  machine.stack = [] ∧ machine.memory = .empty ∧ machine.logs = [] ∧
  machine.output = [] ∧ machine.returnData = [] ∧ machine.error = none

/-- Successful canonical attest calls must implement the model on every storage slot.
This includes authorization and result validation; it does not assume acceptance. -/
def AttestationRefinement : Prop :=
  ∀ (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State) (call : Dovetail.Ethereum.Ballot.Attestation)
    (environment : Sevm) (before after : Devm),
    (∃ chain, config.Valid chain) → SupportedFork environment.benvStat.fork →
    FrameStart before → Represents config state environment before →
    CallInput environment call → Exec 0 environment before (.ok after) →
    Dovetail.Ethereum.Ballot.Accepts config state call ∧
    Represents config (Dovetail.Ethereum.Ballot.step config state call) environment after

/-- Valid calls with a conservative frame gas allowance must have a successful execution.
The calldata bound matches the managed profile; it also excludes signed-length
wraparound in the Solidity ABI decoder. This obligation prevents a safety proof
from being satisfied by universal reversion. -/
def AttestationProgress : Prop :=
  ∀ (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State) (call : Dovetail.Ethereum.Ballot.Attestation)
    (environment : Sevm) (before : Devm),
    (∃ chain, config.Valid chain) → SupportedFork environment.benvStat.fork →
    FrameStart before → Represents config state environment before →
    CallInput environment call → Dovetail.Ethereum.Ballot.Accepts config state call →
    environment.data.length ≤ 1_048_576 → 2_000_000 ≤ before.gasLeft →
    ∃ after, Nonempty (Exec 0 environment before (.ok after)) ∧
      Represents config (Dovetail.Ethereum.Ballot.step config state call) environment after

end DovetailEthereum.Ballot
