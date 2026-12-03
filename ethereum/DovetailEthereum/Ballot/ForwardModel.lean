import DovetailEthereum.Ballot.Refinement
import DovetailEthereum.Ballot.GetterWords

/-! Model facts used as inputs to the bounded execution proofs. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

/-- Machines with the same persistent world represent the same registry. -/
theorem represents_same_state {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {before after : Devm}
    (represented : Represents config state environment before) (same : after.state = before.state) :
    Represents config state environment after := by
  change RepresentsWorld config state environment after.state
  rw [same]
  exact represented

/-- The actual root slot is the model root word. -/
theorem represented_root_word {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {before : Devm}
    (represented : Represents config state environment before) :
    before.getStorVal environment.currentTarget 4 = state.root.val.toB256 := represented 4

/-- The actual packed result slot decodes to the model choice word. -/
theorem represented_choice_word {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {before : Devm}
    (represented : Represents config state environment before) :
    before.getStorVal environment.currentTarget 5 &&& 255 = state.choice.val.toB256 := by
  have stored : before.getStorVal environment.currentTarget 5 =
      (Dovetail.Ethereum.Ballot.packedResult state).toB256 := represented 5
  rw [stored, packed_choice_value]

/-- Every actual packed signer byte decodes to the model Boolean word. -/
theorem represented_flag_word {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {before : Devm}
    (represented : Represents config state environment before)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    before.getStorVal environment.currentTarget 5 / (256 ^ (participant.val + 1)).toB256 &&& 255 =
      abiBool (state.signed participant) := by
  have stored : before.getStorVal environment.currentTarget 5 =
      (Dovetail.Ethereum.Ballot.packedResult state).toB256 := represented 5
  rw [stored]
  exact packed_signer_value state participant

/-- Each actual roster read is the approved model address word. -/
theorem represented_participant {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {before : Devm}
    (chain : Nat) (valid : config.Valid chain) (represented : Represents config state environment before)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    addressSlotReadWord (before.getStorVal environment.currentTarget (participant.val + 1).toB256) =
      (config.participants participant).val.toB256 := by
  rw [represented, B256.toNat_toB256_of_lt (by have := participant.isLt; omega)]
  exact participant_value config state chain valid participant

/-- The EVM caller comparison is exactly membership at the corresponding model roster position. -/
theorem represented_caller_iff {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {before : Devm}
    (chain : Nat) (valid : config.Valid chain) (represented : Represents config state environment before)
    (sender : Dovetail.Ethereum.Ballot.Address) (caller : environment.caller.toB256 = sender.val.toB256)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    (environment.caller.toB256 =
      addressSlotReadWord (before.getStorVal environment.currentTarget (participant.val + 1).toB256)) ↔
      config.participants participant = sender := by
  rw [caller, represented_participant chain valid represented participant]
  constructor
  · intro equal
    exact (address_encoding_injective equal).symm
  · intro equal
    rw [equal]

/-- An accepted sender satisfies the actual three-address authorization predicate. -/
theorem accepted_authorization {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {call : Dovetail.Ethereum.Ballot.Attestation}
    {environment : Sevm} {before : Devm}
    (chain : Nat) (valid : config.Valid chain) (represented : Represents config state environment before)
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (accepted : Dovetail.Ethereum.Ballot.Accepts config state call) :
    environment.caller.toB256 = (before.getStorVal environment.currentTarget 1).toAdr.toB256 ∨
      environment.caller.toB256 = (before.getStorVal environment.currentTarget 2).toAdr.toB256 ∨
      environment.caller.toB256 = (before.getStorVal environment.currentTarget 3).toAdr.toB256 := by
  obtain ⟨participant, member⟩ := accepted.2.2.1
  have equal := (represented_caller_iff chain valid represented call.sender caller participant).mpr member
  rw [addressSlotReadWord_eq_toAdr_toB256] at equal
  fin_cases participant
  · exact Or.inl equal
  · exact Or.inr (Or.inl equal)
  · exact Or.inr (Or.inr equal)

/-- Model acceptance supplies the actual nonzero root and unsigned choice-range guards. -/
theorem accepted_word_guards {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {call : Dovetail.Ethereum.Ballot.Attestation}
    {environment : Sevm} {before : Devm}
    (chain : Nat) (valid : config.Valid chain) (represented : Represents config state environment before)
    (accepted : Dovetail.Ethereum.Ballot.Accepts config state call) :
    call.root.val.toB256 ≠ 0 ∧ B256.ltCheck (call.choice.val.toB256 &&& 255)
      (before.getStorVal environment.currentTarget 3 / (2 ^ 160 : Nat).toB256 &&& 255) ≠ 0 := by
  constructor
  · intro zero
    exact accepted.2.2.2.1 (word_encoding_injective zero)
  · rw [choice_mask_canonical, represented 3, show (3 : B256).toNat = 3 from rfl, packed_choices_value config state chain valid]
    apply B256.ltCheck_ne_zero_of_toNat_lt
    rw [B256.toNat_toB256_of_lt (by have := call.choice.isLt; omega),
      B256.toNat_toB256_of_lt (by have := valid.2.2.2.2.2; omega)]
    exact accepted.2.2.2.2.1

/-- Accepted model inputs satisfy the actual locked-result compatibility predicate. -/
theorem accepted_compatible {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {call : Dovetail.Ethereum.Ballot.Attestation}
    {environment : Sevm} {before : Devm}
    (represented : Represents config state environment before)
    (accepted : Dovetail.Ethereum.Ballot.Accepts config state call) :
    ResultCompatible environment before.state call.root.val.toB256 call.choice.val.toB256 := by
  have rootRead := represented 4
  have packedRead := represented 5
  change (before.state.get environment.currentTarget).stor.get 4 = state.root.val.toB256 at rootRead
  change (before.state.get environment.currentTarget).stor.get 5 =
    (Dovetail.Ethereum.Ballot.packedResult state).toB256 at packedRead
  rcases accepted.2.2.2.2.2 with empty | ⟨rootSame, choiceSame⟩
  · exact Or.inl (rootRead.trans (by rw [empty]; rfl))
  · refine Or.inr ⟨rootRead.trans (by rw [rootSame]), ?_⟩
    rw [packedRead, packed_choice_value, choice_mask_canonical, choiceSame]

/-- Recording an attestation cannot turn a finalized registry back into an unfinished registry. -/
theorem record_conjunction_monotone (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (call : Dovetail.Ethereum.Ballot.Attestation)
    (finalized : ((state.signed 0 && state.signed 1) && state.signed 2) = true) :
    (((Dovetail.Ethereum.Ballot.record config state call).signed 0 &&
      (Dovetail.Ethereum.Ballot.record config state call).signed 1) &&
      (Dovetail.Ethereum.Ballot.record config state call).signed 2) = true := by
  have old : (state.signed 0 = true ∧ state.signed 1 = true) ∧ state.signed 2 = true := by
    simpa only [Bool.and_eq_true] using finalized
  obtain ⟨⟨first, second⟩, last⟩ := old
  simp only [Dovetail.Ethereum.Ballot.record, first, second, last, Bool.true_or, Bool.true_and]

/-- A represented recorded flag satisfies the exact caller-dependent assertion used by the runtime. -/
theorem recorded_flag_expected {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {call : Dovetail.Ethereum.Ballot.Attestation}
    {environment : Sevm} {before : Devm}
    (chain : Nat) (valid : config.Valid chain)
    (represented : Represents config (Dovetail.Ethereum.Ballot.record config state call) environment before)
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    (Dovetail.Ethereum.Ballot.record config state call).signed participant =
      (state.signed participant || decide (environment.caller.toB256 =
        addressSlotReadWord (before.getStorVal environment.currentTarget (participant.val + 1).toB256))) := by
  simp only [represented_caller_iff chain valid represented call.sender caller participant]
  rfl

end DovetailEthereum.Ballot
