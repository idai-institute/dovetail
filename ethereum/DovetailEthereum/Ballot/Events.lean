import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardRuntime
import DovetailEthereum.Ballot.GasBehavior
import DovetailEthereum.Ballot.SuccessfulGuards
import DovetailEthereum.Ballot.Arbitrary
import DovetailEthereum.Ballot.GetterFinalized
import Blanc.Lift.GasErasureRun

/-! Exact event correspondence for arbitrary successful attestation frames. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift
open private address_word from DovetailEthereum.Ballot.Arbitrary

/-- The Solidity ABI representation of one model event, including its emitting account. -/
def eventLog (address : Adr) : Dovetail.Ethereum.Ballot.Event → Log
  | .attested sender root choice =>
    ⟨address, [0x430dddc259e95f54ee20a26722cb44012af5efe3765ddea2edb3675c0e23cd91,
      sender.val.toB256, root.val.toB256], choice.val.toB256.toBytes⟩
  | .finalized root choice =>
    ⟨address, [0x229a74f8f240839ae623fe7162e0d104069125357819563bcc91b95fe57c9e5a,
      root.val.toB256], choice.val.toB256.toBytes⟩

/-- The forward walk's Boolean event condition is exactly the model's first-finalization condition. -/
theorem model_logs (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (call : Dovetail.Ethereum.Ballot.Attestation) (environment : Sevm)
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (accepted : Dovetail.Ethereum.Ballot.Accepts config state call) :
    let updated := Dovetail.Ethereum.Ballot.record config state call
    let oldDone := (state.signed 0 && state.signed 1) && state.signed 2
    let newDone := (updated.signed 0 && updated.signed 1) && updated.signed 2
    [attestedLog environment call.root.val.toB256 call.choice.val.toB256] ++
      (if newDone && !oldDone then [finalizedLog environment call.root.val.toB256 call.choice.val.toB256] else []) =
      (Dovetail.Ethereum.Ballot.events config state call).map (eventLog environment.currentTarget) := by
  dsimp only
  rw [← finalized_bool state, ← finalized_bool (Dovetail.Ethereum.Ballot.record config state call)]
  by_cases old : state.Finalized <;>
    by_cases new : (Dovetail.Ethereum.Ballot.record config state call).Finalized
  all_goals simp only [Dovetail.Ethereum.Ballot.events, accepted, old, new, ite_true, ite_false,
    decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_eq_true, not_true_eq_false, not_false_eq_true,
    and_true, and_false, List.map_append, List.map_cons, List.map_nil, List.append_nil,
    attestedLog, finalizedLog, eventLog, caller]

/-- Every successful attest frame emits precisely the accepted model events, without a minimum-gas or calldata-size premise. -/
theorem attestation_fields_events
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (call : Dovetail.Ethereum.Ballot.Attestation) (environment : Sevm) (before after : Devm)
    (configured : ∃ chain, config.Valid chain) (fork : SupportedFork environment.benvStat.fork)
    (frame : FrameStart before) (represented : Represents config state environment before)
    (codeMatches : environment.code = code)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (value : environment.value = call.value.val.toB256)
    (writable : (!environment.isStatic) = call.writable)
    (rootRead : Sevm.dataWord environment 4 = call.root.val.toB256)
    (choiceRead : Sevm.dataWord environment 36 = call.choice.val.toB256)
    (executed : Exec 0 environment before (.ok after)) :
    after.logs = (Dovetail.Ethereum.Ballot.events config state call).map (eventLog environment.currentTarget) := by
  have accepted := (attestation_fields_refinement config state call environment before after configured fork
    frame represented codeMatches selector caller value writable rootRead choiceRead executed).1
  obtain ⟨chain, valid⟩ := configured
  obtain ⟨lengthGuard, decoderGuard⟩ := runtime_attest_length_guards codeMatches frame.1 selector executed
  have zeroValue : environment.value = 0 := value.trans (by rw [accepted.1]; rfl)
  have dynamic : environment.isStatic = false := by
    have enabled := writable.trans accepted.2.1
    cases h : environment.isStatic
    · rfl
    · rw [h] at enabled
      cases enabled
  have otherFrame : FrameStart (before.withGasLeft 1000000) := frame
  have otherRepresents : Represents config state environment (before.withGasLeft 1000000) := represented
  obtain ⟨result, ⟨witness⟩, _, logs⟩ := runtime_forward config state call environment
    (before.withGasLeft 1000000) chain valid fork otherFrame otherRepresents codeMatches zeroValue dynamic
    caller accepted selector lengthGuard decoderGuard rootRead choiceRead (by rfl)
  have equal := runtime_logs_gas_independent codeMatches fork (Devm.EqModGas.withGasLeft before 1000000)
    executed witness
  exact equal.trans (logs.trans (model_logs config state call environment caller accepted))

/-- Arbitrary successful calldata with the attest selector emits exactly the events of its observed model call. -/
theorem arbitrary_attestation_events
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (environment : Sevm) (before after : Devm)
    (configured : ∃ chain, config.Valid chain) (fork : SupportedFork environment.benvStat.fork)
    (frame : FrameStart before) (represented : Represents config state environment before)
    (codeMatches : environment.code = code)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (executed : Exec 0 environment before (.ok after)) :
    after.logs = (Dovetail.Ethereum.Ballot.events config state (observedCall environment)).map
      (eventLog environment.currentTarget) := by
  apply attestation_fields_events config state (observedCall environment) environment before after
    configured fork frame represented codeMatches selector
  · exact (address_word _).symm
  · exact (toB256_toNat _).symm
  · rfl
  · exact (toB256_toNat _).symm
  · have canonical := runtime_attest_canonical codeMatches frame.1 selector executed
    apply B256.toNat_inj
    change (Sevm.dataWord environment 36).toNat =
      ((Sevm.dataWord environment 36).toNat % 256).toB256.toNat
    rw [B256.toNat_toB256_of_lt (by have bound := Nat.mod_lt (Sevm.dataWord environment 36).toNat (by decide : 0 < 256); omega)]
    exact (congrArg B256.toNat canonical).trans (mask_byte _)
  · exact executed

end DovetailEthereum.Ballot
