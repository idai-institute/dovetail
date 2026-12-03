import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.GetterReturns
import DovetailEthereum.Ballot.GetterWords

/-! Return values of the executed public storage getters. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

/-- The executed participant 0 getter returns exactly its approved address. -/
theorem participant_0_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (chain : Nat) (valid : config.Valid chain)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_00b9_c44 (.halted after)) :
    after.output = (config.participants 0).val.toB256.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_00b9_c44 at run
  winv 2 at run
  bstep run
  winv 9 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[1]? = some t_00cc_c1 from rfl) run
  have effect := address_return _ layout (SFunc.RunCut.uncut run)
  change after.output = (addressSlotReadWord (before.getStorVal environment.currentTarget 1) &&&
    (2 ^ 160 - 1 : Nat).toB256).toBytes at effect
  rw [represented] at effect
  change after.output = (addressSlotReadWord
    (Dovetail.Ethereum.Ballot.storage config state 1).toB256 &&&
    (2 ^ 160 - 1 : Nat).toB256).toBytes at effect
  have decoded : addressSlotReadWord
      (Dovetail.Ethereum.Ballot.storage config state 1).toB256 =
      (config.participants 0).val.toB256 := participant_value config state chain valid 0
  rw [decoded, address_mask_canonical] at effect
  exact effect

/-- The executed participant 1 getter returns exactly its approved address. -/
theorem participant_1_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (chain : Nat) (valid : config.Valid chain)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_01a3_c42 (.halted after)) :
    after.output = (config.participants 1).val.toB256.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_01a3_c42 at run
  winv 2 at run
  bstep run
  winv 9 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[1]? = some t_00cc_c1 from rfl) run
  have effect := address_return _ layout (SFunc.RunCut.uncut run)
  change after.output = (addressSlotReadWord (before.getStorVal environment.currentTarget 2) &&&
    (2 ^ 160 - 1 : Nat).toB256).toBytes at effect
  rw [represented] at effect
  change after.output = (addressSlotReadWord
    (Dovetail.Ethereum.Ballot.storage config state 2).toB256 &&&
    (2 ^ 160 - 1 : Nat).toB256).toBytes at effect
  have decoded : addressSlotReadWord
      (Dovetail.Ethereum.Ballot.storage config state 2).toB256 =
      (config.participants 1).val.toB256 := participant_value config state chain valid 1
  rw [decoded, address_mask_canonical] at effect
  exact effect

/-- The executed participant 2 getter returns exactly its approved address. -/
theorem participant_2_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (chain : Nat) (valid : config.Valid chain)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_0190_c41 (.halted after)) :
    after.output = (config.participants 2).val.toB256.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_0190_c41 at run
  winv 2 at run
  bstep run
  winv 9 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[1]? = some t_00cc_c1 from rfl) run
  have effect := address_return _ layout (SFunc.RunCut.uncut run)
  change after.output = (addressSlotReadWord (before.getStorVal environment.currentTarget 3) &&&
    (2 ^ 160 - 1 : Nat).toB256).toBytes at effect
  rw [represented] at effect
  change after.output = (addressSlotReadWord
    (Dovetail.Ethereum.Ballot.storage config state 3).toB256 &&&
    (2 ^ 160 - 1 : Nat).toB256).toBytes at effect
  have decoded : addressSlotReadWord
      (Dovetail.Ethereum.Ballot.storage config state 3).toB256 =
      (config.participants 2).val.toB256 := participant_value config state chain valid 2
  rw [decoded, address_mask_canonical] at effect
  exact effect

/-- The executed specification getter returns the complete model word. -/
theorem specification_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_0132_c47 (.halted after)) :
    after.output = config.specification.val.toB256.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_0132_c47 at run
  winv 3 at run
  bstep run
  winv 1 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[5]? = some t_013b_c5 from rfl) run
  have effect := word_return _ layout (SFunc.RunCut.uncut run)
  change after.output = (before.getStorVal environment.currentTarget 0).toBytes at effect
  rw [represented] at effect
  exact effect

/-- The executed root getter returns the complete model word. -/
theorem root_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_016a_c38 (.halted after)) :
    after.output = state.root.val.toB256.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_016a_c38 at run
  winv 3 at run
  bstep run
  winv 1 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[5]? = some t_013b_c5 from rfl) run
  have effect := word_return _ layout (SFunc.RunCut.uncut run)
  change after.output = (before.getStorVal environment.currentTarget 4).toBytes at effect
  rw [represented] at effect
  exact effect

/-- The executed choice-count getter returns the approved count. -/
theorem choices_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (chain : Nat) (valid : config.Valid chain)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_00e9_c45 (.halted after)) :
    after.output = config.choices.toB256.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_00e9_c45 at run
  winv 2 at run
  bstep run
  winv 10 at run
  have value : Bytes.toB256 [255] &&& (before.getStorVal environment.currentTarget (Bytes.toB256 [3]) /
      (Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat)) =
      config.choices.toB256 := by
    rw [Blanc.B256.and_comm]
    change before.getStorVal environment.currentTarget 3 / (2 ^ 160 : Nat).toB256 &&& 255 = _
    rw [represented]
    exact packed_choices_value config state chain valid
  rw [value] at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[3]? = some t_00fd_c3 from rfl) run
  have effect := byte_return config.choices.toB256 layout (SFunc.RunCut.uncut run)
  rw [choices_mask_canonical config chain valid] at effect
  exact effect

/-- The executed winning-choice getter returns the model result. -/
theorem winning_choice_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_015d_c49 (.halted after)) :
    after.output = state.choice.val.toB256.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_015d_c49 at run
  winv 2 at run
  bstep run
  winv 5 at run
  have value : Bytes.toB256 [255] &&& before.getStorVal environment.currentTarget (Bytes.toB256 [5]) = state.choice.val.toB256 := by
    rw [Blanc.B256.and_comm]
    change before.getStorVal environment.currentTarget 5 &&& 255 = _
    rw [represented]
    exact packed_choice_value state
  rw [value] at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[3]? = some t_00fd_c3 from rfl) run
  have effect := byte_return state.choice.val.toB256 layout (SFunc.RunCut.uncut run)
  rw [choice_mask_canonical] at effect
  exact effect

/-- The executed signer 0 getter returns exactly its model Boolean. -/
theorem signed_0_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_01b6_c43 (.halted after)) :
    after.output = (abiBool (state.signed 0)).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_01b6_c43 at run
  winv 2 at run
  bstep run
  winv 8 at run
  have value : Bytes.toB256 [255] &&& (before.getStorVal environment.currentTarget (Bytes.toB256 [5]) /
      Bytes.toB256 [1, 0]) = abiBool (state.signed 0) := by
    rw [Blanc.B256.and_comm]
    change before.getStorVal environment.currentTarget 5 / 256 &&& 255 = _
    rw [represented]
    exact packed_signer_value state 0
  rw [value] at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[4]? = some t_0122_c4 from rfl) run
  have effect := bool_return (abiBool (state.signed 0)) layout (SFunc.RunCut.uncut run)
  rw [abiBool_canonical] at effect
  exact effect

/-- The executed signer 1 getter returns exactly its model Boolean. -/
theorem signed_1_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_010f_c46 (.halted after)) :
    after.output = (abiBool (state.signed 1)).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_010f_c46 at run
  winv 2 at run
  bstep run
  winv 8 at run
  have value : Bytes.toB256 [255] &&& (before.getStorVal environment.currentTarget (Bytes.toB256 [5]) /
      Bytes.toB256 [1, 0, 0]) = abiBool (state.signed 1) := by
    rw [Blanc.B256.and_comm]
    change before.getStorVal environment.currentTarget 5 / 65536 &&& 255 = _
    rw [represented]
    exact packed_signer_value state 1
  rw [value] at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[4]? = some t_0122_c4 from rfl) run
  have effect := bool_return (abiBool (state.signed 1)) layout (SFunc.RunCut.uncut run)
  rw [abiBool_canonical] at effect
  exact effect

/-- The executed signer 2 getter returns exactly its model Boolean. -/
theorem signed_2_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_0149_c48 (.halted after)) :
    after.output = (abiBool (state.signed 2)).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_0149_c48 at run
  winv 2 at run
  bstep run
  winv 8 at run
  have value : Bytes.toB256 [255] &&& (before.getStorVal environment.currentTarget (Bytes.toB256 [5]) /
      Bytes.toB256 [1, 0, 0, 0]) = abiBool (state.signed 2) := by
    rw [Blanc.B256.and_comm]
    change before.getStorVal environment.currentTarget 5 / 16777216 &&& 255 = _
    rw [represented]
    exact packed_signer_value state 2
  rw [value] at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[4]? = some t_0122_c4 from rfl) run
  have effect := bool_return (abiBool (state.signed 2)) layout (SFunc.RunCut.uncut run)
  rw [abiBool_canonical] at effect
  exact effect

end DovetailEthereum.Ballot
