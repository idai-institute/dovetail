import DovetailEthereum.Ballot.Creation.Entry

/-! Successful constructor guards preserve the decoded configuration until its stores. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc Blanc.Lift

private def ReachesStores (environment : Sevm) (before after : Devm)
    (memory : Mem) (fields : List B256) : Prop :=
  ∃ gas, SFunc.Run cert.prog environment (St before fields memory gas) t_0244_c7 (.halted after)

macro "reject_constructor_error " run:ident : tactic => `(tactic|
  exact (SFunc.RunP.not_halted (S := [2]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (SFunc.RunCut.uncut $run) rfl).elim)

private theorem choices_gate {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification flag : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_01f8_c7 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_01f8_c7 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · reject_constructor_error run
  · exact ⟨_, SFunc.RunCut.uncut run⟩

private theorem choices_range {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_01e0_c6 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_01e0_c6 at run
  winv 10 at run
  rcases ric_branchTo (by simp) (show cert.prog[7]? = some t_01f8_c7 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_01ef_c6 at run
    winv 7 at run
    exact choices_gate (SFunc.RunCut.uncut run)
  · exact choices_gate (SFunc.RunCut.uncut run)

private theorem distinct_gate {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification flag : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_0194_c6 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_0194_c6 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · reject_constructor_error run
  · exact choices_range (SFunc.RunCut.uncut run)

private theorem last_pair {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification flag : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_0176_c5 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_0176_c5 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[6]? = some t_0194_c6 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_017d_c5 at run
    winv 17 at run
    exact distinct_gate (SFunc.RunCut.uncut run)
  · exact distinct_gate (SFunc.RunCut.uncut run)

private theorem distinct_addresses {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_0142_c4 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_0142_c4 at run
  winv 20 at run
  rcases ric_branchTo (by simp) (show cert.prog[5]? = some t_0176_c5 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_015f_c4 at run
    winv 17 at run
    exact last_pair (SFunc.RunCut.uncut run)
  · exact last_pair (SFunc.RunCut.uncut run)

private theorem nonzero_gate {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification flag : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_0102_c4 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_0102_c4 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · reject_constructor_error run
  · exact distinct_addresses (SFunc.RunCut.uncut run)

private theorem last_address {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification flag : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_00ee_c3 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_00ee_c3 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[4]? = some t_0102_c4 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_00f5_c3 at run
    winv 10 at run
    exact nonzero_gate (SFunc.RunCut.uncut run)
  · exact nonzero_gate (SFunc.RunCut.uncut run)

private theorem nonzero_addresses {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_00ce_c1 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_00ce_c1 at run
  winv 13 at run
  rcases ric_branchTo (by simp) (show cert.prog[3]? = some t_00ee_c3 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_00e1_c1 at run
    winv 10 at run
    exact last_address (SFunc.RunCut.uncut run)
  · exact last_address (SFunc.RunCut.uncut run)

private theorem specification_guard {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_0081_c1 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_0081_c1 at run
  winv 3 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · reject_constructor_error run
  · exact nonzero_addresses (SFunc.RunCut.uncut run)

private theorem chain_gate {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification flag : B256}
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: choices :: p2 :: p1 :: p0 :: specification :: []) memory gas) t_0041_c1 (.halted after)) :
    ReachesStores environment before after memory (choices :: p2 :: p1 :: p0 :: specification :: []) := by
  have run := SFunc.Run.cut execution
  unfold t_0041_c1 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · reject_constructor_error run
  · exact specification_guard (SFunc.RunCut.uncut run)

private theorem chain_id_step {environment : Sevm} {before after : Devm}
    {stack : List B256} {memory : Mem} {gas : Nat}
    (execution : Ninst.Run environment (St before stack memory gas) (.reg .chainid) after) :
    ∃ gas', after = St before (environment.benvStat.chainId.toB256 :: stack) memory gas' := by
  obtain ⟨_, run⟩ := of_run_reg execution
  simp only [Rinst.run, Rinst.runCore] at run
  split at run
  · have pushed := Devm.pushBurn_of_pushItem run
    have shape : after.stack = environment.benvStat.chainId.toB256 :: stack := by
      simpa only [Stack.Push, Split, St.stack, List.cons_append, List.nil_append] using pushed.stack
    have same := St.of_stackRel pushed
    rw [shape] at same
    exact ⟨_, same⟩
  · cases run

/-- Every successful guard path reaches the stores with the original five decoded fields. -/
theorem constructor_guards {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {choices p2 p1 p0 specification : B256}
    (execution : SFunc.Run cert.prog environment
      (St before [choices, p2, p1, p0, specification] memory gas) t_002f_c0 (.halted after)) :
    ∃ gas', SFunc.Run cert.prog environment
      (St before [choices, p2, p1, p0, specification] memory gas') t_0244_c7 (.halted after) := by
  have run := SFunc.Run.cut execution
  unfold t_002f_c0 at run
  winv 1 at run
  obtain ⟨_, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := chain_id_step step
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[1]? = some t_0041_c1 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_003a_c0 at run
    winv 1 at run
    obtain ⟨_, step, run⟩ := ric_next run
    obtain ⟨_, rfl⟩ := chain_id_step step
    winv 2 at run
    exact chain_gate (SFunc.RunCut.uncut run)
  · exact chain_gate (SFunc.RunCut.uncut run)

end DovetailEthereum.Ballot.Creation
