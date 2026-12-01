import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Specification
import DovetailEthereum.Ballot.Decoder
import DovetailEthereum.Ballot.StorageBridge

/-! Public-call consequences stated in the protocol model's input types. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

/-- Canonical attestation calldata has the exact public attest selector. -/
theorem calldata_selector {environment : Sevm} {call : Dovetail.Ethereum.Ballot.Attestation}
    {suffix : Bytes} (data : environment.data = calldata call suffix) :
    Sevm.selector environment = (0xd1143450 : B256) := by
  rw [Sevm.selector_eq_toB256_takeD_four, data]
  simp only [calldata, List.append_assoc]
  rw [List.takeD_eq_take 0 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
  rfl

/-- The canonical ABI encoding reads back the model's complete root word. -/
theorem calldata_root {environment : Sevm} {call : Dovetail.Ethereum.Ballot.Attestation}
    {suffix : Bytes} (data : environment.data = calldata call suffix) :
    Sevm.dataWord environment 4 = call.root.val.toB256 := by
  apply dataWord_of_append (pre := [0xd1, 0x14, 0x34, 0x50])
    (post := call.choice.val.toB256.toBytes ++ suffix) rfl
  simpa only [calldata, List.append_assoc] using data

/-- The canonical ABI encoding reads back the model's uint8 choice word. -/
theorem calldata_choice {environment : Sevm} {call : Dovetail.Ethereum.Ballot.Attestation}
    {suffix : Bytes} (data : environment.data = calldata call suffix) :
    Sevm.dataWord environment 36 = call.choice.val.toB256 := by
  apply dataWord_of_append (pre := [0xd1, 0x14, 0x34, 0x50] ++ call.root.val.toB256.toBytes)
    (post := suffix) (by simp only [List.length_append, List.length_cons, List.length_nil, B256.length_toBytes]; rfl)
  simpa only [calldata, List.append_assoc] using data

/-- A successful model-linked public call carries zero value. -/
theorem runtime_call_zero_value {environment : Sevm} {before after : Devm}
    {call : Dovetail.Ethereum.Ballot.Attestation}
    (frame : FrameStart before) (input : CallInput environment call)
    (execution : Exec 0 environment before (.ok after)) : call.value = 0 := by
  apply word_encoding_injective
  have zero := runtime_requires_zero_value input.1 frame.1 execution
  exact input.2.2.1.symm.trans zero

/-- A successful public call authenticates its model sender against the configured roster,
without assuming a canonical calldata encoding. -/
theorem runtime_fields_member {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {sender : Dovetail.Ethereum.Ballot.Address}
    {environment : Sevm} {before after : Devm} (chain : Nat) (valid : config.Valid chain)
    (fork : SupportedFork environment.benvStat.fork) (frame : FrameStart before)
    (represented : Represents config state environment before)
    (codeMatches : environment.code = code)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (senderMatches : environment.caller.toB256 = sender.val.toB256)
    (execution : Exec 0 environment before (.ok after)) :
    ∃ i, config.participants i = sender := by
  obtain ⟨slot, member, caller⟩ := runtime_attest_authorized codeMatches frame.1 fork selector execution
  have atSlot (i : Dovetail.Ethereum.Ballot.Participant)
      (caller : environment.caller = (before.getStorVal environment.currentTarget (i.val + 1).toB256).toAdr) :
      config.participants i = sender := by
    have equal := congrArg Adr.toB256 caller
    rw [← addressSlotReadWord_eq_toAdr_toB256, represented,
      B256.toNat_toB256_of_lt (by have bound := i.isLt; omega : i.val + 1 < 2 ^ 256),
      participant_value config state chain valid, senderMatches] at equal
    exact (address_encoding_injective equal).symm
  have slots : slot = 1 ∨ slot = 2 ∨ slot = 3 := by
    simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using member
  rcases slots with rfl | rfl | rfl
  · exact ⟨0, atSlot 0 caller⟩
  · exact ⟨1, atSlot 1 caller⟩
  · exact ⟨2, atSlot 2 caller⟩

/-- A successful model-linked public call comes from the configured model roster. -/
theorem runtime_call_member {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {call : Dovetail.Ethereum.Ballot.Attestation}
    {environment : Sevm} {before after : Devm} (chain : Nat) (valid : config.Valid chain)
    (fork : SupportedFork environment.benvStat.fork) (frame : FrameStart before)
    (represented : Represents config state environment before) (input : CallInput environment call)
    (execution : Exec 0 environment before (.ok after)) :
    ∃ i, config.participants i = call.sender := by
  obtain ⟨suffix, data⟩ := input.2.2.2.2
  exact runtime_fields_member chain valid fork frame represented input.1
    (calldata_selector data) input.2.1 execution

end DovetailEthereum.Ballot
