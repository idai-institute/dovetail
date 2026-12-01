import DovetailEthereum.Ballot.Creation.Lift
import DovetailEthereum.Ballot.Creation.Memory
import Blanc.Lift.InvWalkWorld
import Blanc.Lift.InvWalkOps
import Blanc.Lift.WalkInvKit

/-! Inverting the actual constructor's fixed-width ABI decoder. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc Blanc.Lift

/-- The address decoder returns its loaded word, checks its upper bits and preserves memory. -/
theorem decode_address {environment : Sevm} {before : Devm} {memory : Mem}
    {gas : Nat} {offset returnTag value : B256} {tail : List B256} {outcome : Outcome}
    (read : Bytes.toB256 (memory.read offset.toNat 32).1 = value)
    (unchanged : (memory.read offset.toNat 32).2 = memory)
    (execution : SFunc.Run cert.prog environment
      (St before (offset :: returnTag :: tail) memory gas) t_02a6_c10 outcome) :
    ∃ gas', outcome = .returned (St before (value :: tail) memory gas') ∧
      value = ((2 ^ 160 - 1 : Nat).toB256 &&& value) := by
  have run := SFunc.Run.cut execution
  unfold t_02a6_c10 at run
  winv 3 at run
  rw [read, unchanged] at run
  winv 10 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨canonical, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  have validAddress := B256.eq_of_eqCheck_ne_zero canonical
  unfold t_02bd_c10 at run
  winv 4 at run
  obtain ⟨gas', returned⟩ := ric_ret run
  refine ⟨gas', ?_, ?_⟩
  · exact Seg.done.inj returned
  · change value = value &&& (2 ^ 160 - 1 : Nat).toB256 at validAddress
    exact validAddress.trans (Blanc.B256.and_comm _ _)

private theorem address_call {environment : Sevm} {before : Devm} {memory : Mem}
    {gas : Nat} {offset returnTag value : B256} {tail : List B256}
    {continuation : SFunc} {outcome : Seg}
    (read : Bytes.toB256 (memory.read offset.toNat 32).1 = value)
    (unchanged : (memory.read offset.toNat 32).2 = memory)
    (execution : SFunc.RunCut cert.prog environment []
      (St before (678 :: offset :: returnTag :: tail) memory gas)
      (.callNext 10 continuation) outcome) :
    ∃ gas', SFunc.RunCut cert.prog environment []
      (St before (value :: tail) memory gas') continuation outcome := by
  obtain ⟨_, returned | halted⟩ := ric_call
    (show cert.prog[10]? = some t_02a6_c10 from rfl) execution
  · obtain ⟨middle, run, next⟩ := returned
    obtain ⟨_, equal, _⟩ := decode_address read unchanged run
    cases equal
    exact ⟨_, next⟩
  · obtain ⟨_, run, _⟩ := halted
    obtain ⟨_, impossible, _⟩ := decode_address read unchanged run
    cases impossible

private theorem signed_less_step {environment : Sevm} {before after : Devm}
    {x y : B256} {stack : List B256} {memory : Mem} {gas : Nat}
    (execution : Ninst.Run environment (St before (x :: y :: stack) memory gas) (.reg .slt) after) :
    ∃ gas', after = St before (B256.sltCheck x y :: stack) memory gas' := by
  obtain ⟨_, run⟩ := of_run_reg execution
  simp only [Rinst.run, Rinst.runCore] at run
  exact St.of_diff (v := B256.sltCheck) (Devm.diffBurn_of_applyBinary run)

private theorem decode_constructor_memory (config : Dovetail.Ethereum.Ballot.Config) (memory : Mem)
    (reads : ∀ index : Fin 5, Bytes.toB256 (memory.read (128 + 32 * index.val) 32).1 =
      argumentWord config index)
    (kept : ∀ offset length : Nat, offset + length ≤ 160 →
      (memory.read (128 + offset) length).2 = memory)
    {environment : Sevm} {before : Devm} {gas : Nat} {returnTag : B256}
    {tail : List B256} {outcome : Outcome}
    (execution : SFunc.Run cert.prog environment
      (St before (128 :: 288 :: returnTag :: tail) memory gas)
      t_02c2_c8 outcome) :
    ∃ gas', outcome = .returned (St before
      (config.choices.toB256 :: (config.participants 2).val.toB256 ::
        (config.participants 1).val.toB256 :: (config.participants 0).val.toB256 ::
        config.specification.val.toB256 :: tail) memory gas') := by
  have read0 : Bytes.toB256 (memory.read 128 32).1 = config.specification.val.toB256 := reads 0
  have read4 : Bytes.toB256 (memory.read 256 32).1 = config.choices.toB256 := reads 4
  have run := SFunc.Run.cut execution
  unfold t_02c2_c8 at run
  winv 10 at run
  obtain ⟨_, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := signed_less_step step
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  unfold t_02da_c8 at run
  winv 3 at run
  simp only [show (128 : B256).toNat = 128 from rfl] at run
  rw [read0, kept 0 32 (by decide)] at run
  winv 7 at run
  obtain ⟨_, run⟩ := address_call (offset := 160) (reads 1)
    (kept 32 32 (by decide)) run
  unfold t_02ea_c8 at run
  winv 8 at run
  obtain ⟨_, run⟩ := address_call (offset := 192) (reads 2)
    (kept 64 32 (by decide)) run
  unfold t_02f8_c8 at run
  winv 8 at run
  obtain ⟨_, run⟩ := address_call (offset := 224) (reads 3)
    (kept 96 32 (by decide)) run
  unfold t_0306_c8 at run
  winv 7 at run
  simp only [show ((128 : B256) + Bytes.toB256 [128]).toNat = 256 from rfl] at run
  rw [read4, kept 128 32 (by decide)] at run
  winv 6 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  unfold t_031c_c8 at run
  winv 13 at run
  obtain ⟨gas', returned⟩ := ric_ret run
  exact ⟨gas', Seg.done.inj returned⟩

/-- The actual ABI decoder returns all five approved constructor words in stack order. -/
theorem decode_constructor (config : Dovetail.Ethereum.Ballot.Config)
    {environment : Sevm} {before : Devm} {gas : Nat} {returnTag : B256}
    {tail : List B256} {outcome : Outcome}
    (execution : SFunc.Run cert.prog environment
      (St before (128 :: 288 :: returnTag :: tail) (argumentMemory config) gas)
      t_02c2_c8 outcome) :
    ∃ gas', outcome = .returned (St before
      (config.choices.toB256 :: (config.participants 2).val.toB256 ::
        (config.participants 1).val.toB256 :: (config.participants 0).val.toB256 ::
        config.specification.val.toB256 :: tail) (argumentMemory config) gas') :=
  decode_constructor_memory config (argumentMemory config) (argumentMemory_word config)
    (argumentMemory_read_self config) execution

end DovetailEthereum.Ballot.Creation
