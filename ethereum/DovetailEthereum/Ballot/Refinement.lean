import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.RuntimeResult
import DovetailEthereum.Ballot.Inputs
import DovetailEthereum.Ballot.Updates

/-! Successful execution of the exact runtime refines the registry model. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem choice_value (choice : Dovetail.Ethereum.Ballot.Choice) :
    choice.val.toB256.toNat = choice.val :=
  B256.toNat_toB256_of_lt (by have bound := choice.isLt; omega)

private theorem choice_mask (choice : Dovetail.Ethereum.Ballot.Choice) :
    (choice.val.toB256 &&& 255) = choice.val.toB256 := by
  apply B256.toNat_inj
  simp only [mask_byte, choice_value, Nat.mod_eq_of_lt choice.isLt]

private theorem count_value (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (chain : Nat) (valid : config.Valid chain) :
    (((Dovetail.Ethereum.Ballot.storage config state 3).toB256 / (2 ^ 160 : Nat).toB256) &&& 255).toNat =
      config.choices := by
  rw [mask_byte, B256.toNat_div (by decide +kernel : (2 ^ 160 : Nat).toB256 ≠ 0),
    storage_value config state chain 3 valid,
    B256.toNat_toB256_of_lt (by decide +kernel : 2 ^ 160 < 2 ^ 256),
    Dovetail.Ethereum.Ballot.packed_choices]
  apply Nat.mod_eq_of_lt
  have bound := valid.2.2.2.2.2
  omega

/-- The bytecode's locked-result check is exactly the model's compatibility condition. -/
theorem model_compatible {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {world : Jaune.State}
    (represented : RepresentsWorld config state environment world)
    (root : Dovetail.Ethereum.Ballot.Word) (choice : Dovetail.Ethereum.Ballot.Choice)
    (compatible : ResultCompatible environment world root.val.toB256 choice.val.toB256) :
    state.root = 0 ∨ (state.root = root ∧ state.choice = choice) := by
  have storedRoot := represented 4
  change (world.get environment.currentTarget).stor.get 4 = state.root.val.toB256 at storedRoot
  have storedChoice := represented 5
  change (world.get environment.currentTarget).stor.get 5 =
    (Dovetail.Ethereum.Ballot.packedResult state).toB256 at storedChoice
  rcases compatible with empty | matched
  · exact Or.inl (word_encoding_injective (storedRoot.symm.trans empty))
  · refine Or.inr ⟨word_encoding_injective (storedRoot.symm.trans matched.1), ?_⟩
    have same := congrArg B256.toNat matched.2
    rw [storedChoice, packed_choice_word, choice_mask, choice_value] at same
    exact Fin.ext same

/-- The concrete locking operation represents the proposed model root and choice. -/
theorem lock_represents {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {world : Jaune.State}
    (represented : RepresentsWorld config state environment world)
    (root : Dovetail.Ethereum.Ballot.Word) (choice : Dovetail.Ethereum.Ballot.Choice)
    (compatible : ResultCompatible environment world root.val.toB256 choice.val.toB256) :
    RepresentsWorld config {state with root := root, choice := choice} environment
      (lockWorld environment world root.val.toB256 choice.val.toB256) := by
  by_cases empty : (world.get environment.currentTarget).stor.get 4 = 0
  · rw [lockWorld, ite_eq_left empty, choice_mask]
    have written := represents_choice (represents_root represented root) choice
    simpa only [State.setStorVal_get_self,
      Stor.get_set_ne _ (by decide +kernel : (4 : B256) ≠ 5)] using written
  · rw [lockWorld, ite_eq_right empty]
    have nonzero : state.root ≠ 0 := by
      intro zero
      apply empty
      rw [represented 4]
      change state.root.val.toB256 = 0
      rw [zero]
      rfl
    obtain ⟨rootMatch, choiceMatch⟩ := (model_compatible represented root choice compatible).resolve_left nonzero
    have same : {state with root := root, choice := choice} = state := by
      cases state
      simp_all
    rw [same]
    exact represented

/-- The complete concrete body update represents the accepted model record. -/
theorem record_represents {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {world : Jaune.State}
    (chain : Nat) (valid : config.Valid chain) (call : Dovetail.Ethereum.Ballot.Attestation)
    (caller : environment.caller.toB256 = call.sender.val.toB256)
    (represented : RepresentsWorld config state environment world)
    (compatible : ResultCompatible environment world call.root.val.toB256 call.choice.val.toB256) :
    RepresentsWorld config (Dovetail.Ethereum.Ballot.record config state call) environment
      (markAll environment (lockWorld environment world call.root.val.toB256 call.choice.val.toB256)) := by
  have locked := lock_represents represented call.root call.choice compatible
  have marked := marks_represents chain valid call.sender caller locked
  simpa only [markAll, Dovetail.Ethereum.Ballot.record] using marked

/-- Successful attest execution implements the registry transition when its decoded
fields match the model. The calldata itself can be arbitrary. -/
theorem attestation_fields_refinement
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (call : Dovetail.Ethereum.Ballot.Attestation) (environment : Sevm) (before after : Devm)
    (configured : ∃ chain, config.Valid chain) (fork : SupportedFork environment.benvStat.fork)
    (frame : FrameStart before) (represented : Represents config state environment before)
    (codeMatches : environment.code = code)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (senderMatches : environment.caller.toB256 = call.sender.val.toB256)
    (valueMatches : environment.value = call.value.val.toB256)
    (writableMatches : (!environment.isStatic) = call.writable)
    (rootMatches : Sevm.dataWord environment 4 = call.root.val.toB256)
    (choiceMatches : Sevm.dataWord environment 36 = call.choice.val.toB256)
    (execution : Exec 0 environment before (.ok after)) :
    Dovetail.Ethereum.Ballot.Accepts config state call ∧
      Represents config (Dovetail.Ethereum.Ballot.step config state call) environment after := by
  obtain ⟨chain, valid⟩ := configured
  have result := runtime_attest_result codeMatches frame.1 fork selector execution
  rw [rootMatches, choiceMatches] at result
  obtain ⟨dynamic, nonzero, inRange, compatible, effect⟩ := result
  have world := represents_world.mp represented
  have rootNonzero : call.root ≠ 0 := by
    intro zero
    rw [zero] at nonzero
    exact nonzero rfl
  have choiceInRange : call.choice.val < config.choices := by
    have order := B256.toNat_lt_toNat (B256.lt_of_ltCheck_ne_zero inRange)
    have stored := world 3
    change (before.state.get environment.currentTarget).stor.get 3 =
      (Dovetail.Ethereum.Ballot.storage config state 3).toB256 at stored
    rw [stored, choice_mask, choice_value, count_value config state chain valid] at order
    exact order
  have writable : call.writable = true := by
    simpa only [dynamic, Bool.not_false] using writableMatches.symm
  have zeroValue : call.value = 0 :=
    word_encoding_injective (valueMatches.symm.trans (runtime_requires_zero_value codeMatches frame.1 execution))
  have accepted : Dovetail.Ethereum.Ballot.Accepts config state call :=
    ⟨zeroValue, writable,
      runtime_fields_member chain valid fork frame represented codeMatches selector senderMatches execution,
      rootNonzero, choiceInRange, model_compatible world call.root call.choice compatible⟩
  refine ⟨accepted, ?_⟩
  rw [Dovetail.Ethereum.Ballot.step, ite_eq_left accepted]
  change RepresentsWorld config (Dovetail.Ethereum.Ballot.record config state call) environment after.state
  change after.state = _ at effect
  rw [effect]
  exact record_represents chain valid call senderMatches world compatible

/-- Every successful canonical attest call executes the exact registry transition,
including authorization, nonpayability, static-mode rejection, result guards,
root locking and all three signer fields. -/
theorem attestation_refinement : AttestationRefinement := by
  intro config state call environment before after configured fork frame represented input execution
  obtain ⟨suffix, data⟩ := input.2.2.2.2
  exact attestation_fields_refinement config state call environment before after configured fork
    frame represented input.1 (calldata_selector data) input.2.1 input.2.2.1 input.2.2.2.1
    (calldata_root data) (calldata_choice data) execution

end DovetailEthereum.Ballot
