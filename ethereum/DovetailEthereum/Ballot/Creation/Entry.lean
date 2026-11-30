import DovetailEthereum.Ballot.Creation.Decoder
import Blanc.Lift.AccumulatedWalk

/-! The executed constructor prelude copies and decodes the approved configuration. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

private theorem code_size_step {environment : Sevm} {before after : Devm}
    {stack : List B256} {memory : Mem} {gas : Nat}
    (execution : Ninst.Run environment (St before stack memory gas) (.reg .codesize) after) :
    ∃ gas', after = St before (environment.code.size.toB256 :: stack) memory gas' := by
  have pushed := of_run_codesize execution
  have shape : after.stack = environment.code.size.toB256 :: stack := by
    simpa only [Stack.Push, Split, St.stack, List.cons_append, List.nil_append] using pushed.stack
  have same := St.of_stackRel pushed
  rw [shape] at same
  exact ⟨_, same⟩

/-- A successful constructor rejects value and reaches its guards with the approved decoded fields. -/
theorem constructor_entry (config : Dovetail.Ethereum.Ballot.Config)
    {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = inputCode config)
    (emptyStack : before.stack = []) (emptyMemory : before.memory = Mem.empty)
    (execution : Exec 0 environment before (.ok after)) :
    environment.value = 0 ∧ ∃ gas, SFunc.Run cert.prog environment
      (St before (config.choices.toB256 :: (config.participants 2).val.toB256 ::
        (config.participants 1).val.toB256 :: (config.participants 0).val.toB256 ::
        config.specification.val.toB256 :: []) (argumentMemory config) gas)
      t_002f_c0 (.halted after) := by
  obtain ⟨entry, lookup, execution⟩ := constructor_lift config codeMatches execution
  have entryEq : entry = t_0000_c0 := Option.some.inj (lookup.symm.trans rfl)
  subst entry
  have run := SFunc.Run.cut execution
  rw [St.self emptyStack emptyMemory] at run
  unfold t_0000_c0 at run
  winv 7 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨nonzero, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  have zero := B256.eq_of_eqCheck_ne_zero nonzero
  refine ⟨zero, ?_⟩
  unfold t_0010_c0 at run
  winv 4 at run
  simp only [show (Bytes.toB256 [64]).toNat = 64 from rfl,
    show Bytes.toB256 [128] = (128 : B256) from rfl] at run
  have layout := FpM.init (128 : B256)
  rw [layout.fp, B256.toB256_toBytes, layout.read_self (by decide : 64 + 32 ≤ 96)] at run
  winv 1 at run
  obtain ⟨_, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := code_size_step step
  rw [codeMatches, inputCode_size] at run
  winv 4 at run
  obtain ⟨_, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_codecopy step
  simp only [show (128 : B256).toNat = 128 from rfl,
    show (Bytes.toB256 [9, 155]).toNat = 2459 from rfl,
    show ((2619 : Nat).toB256 - Bytes.toB256 [9, 155]).toNat = 160 from rfl,
    show Linst.toUInt8 .stop = (0 : UInt8) from rfl] at run
  rw [codeMatches, argument_window] at run
  winv 9 at run
  obtain ⟨_, returned | halted⟩ := ric_call
    (show cert.prog[8]? = some t_02c2_c8 from rfl) run
  · obtain ⟨middle, decoded, next⟩ := returned
    obtain ⟨_, same⟩ := decode_constructor config decoded
    cases same
    exact ⟨_, SFunc.RunCut.uncut next⟩
  · obtain ⟨_, decoded, _⟩ := halted
    obtain ⟨_, impossible⟩ := decode_constructor config decoded
    cases impossible

end DovetailEthereum.Ballot.Creation
