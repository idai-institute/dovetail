import DovetailEthereum.Ballot.Entry

/-! The attest selector's path through the exact runtime dispatcher. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

/-- Every successful frame with the attest selector reaches the attest wrapper.
The dispatcher changes only memory and gas; the same persistent state, caller,
and calldata reach the wrapper. No assumption that the call is authorized is used. -/
theorem attest_dispatch {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) :
    ∃ gas, SFunc.Run cert.prog environment
      (St before [0xd1143450] (before.memory.write 64 (128 : B256).toBytes) gas)
      t_017b_c40 (.halted after) := by
  obtain ⟨entry, lookup, execution⟩ := runtime_lift codeMatches execution
  have entryEq : entry = t_0000_c0 := Option.some.inj (lookup.symm.trans rfl)
  subst entry
  have run := SFunc.Run.cut execution
  rw [St.self emptyStack rfl] at run
  unfold t_0000_c0 at run
  winv 7 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  unfold t_0010_c0 at run
  winv 6 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  unfold t_001a_c0 at run
  winv 4 at run
  have selected : Sevm.dataWord environment (Bytes.toB256 [0]) >>>
      (Bytes.toB256 [224]).toNat = (0xd1143450 : B256) := selector
  rw [selected] at run
  winv 4 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨impossible, _, _⟩
  swap
  · exact (impossible (by decide +kernel)).elim
  unfold t_002b_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[38]? = some t_016a_c38 from rfl) run with
    ⟨_, _, run⟩ | ⟨impossible, _, _⟩
  swap
  · exact (impossible (by decide +kernel)).elim
  unfold t_0036_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[39]? = some t_0173_c39 from rfl) run with
    ⟨_, _, run⟩ | ⟨impossible, _, _⟩
  swap
  · exact (impossible (by decide +kernel)).elim
  unfold t_0041_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[40]? = some t_017b_c40 from rfl) run with
    ⟨impossible, _, _⟩ | ⟨_, _, run⟩
  · have nonzero : B256.eqCheck (Bytes.toB256 [209, 20, 52, 80]) (0xd1143450 : B256) ≠ 0 := by decide +kernel
    exact (nonzero impossible).elim
  · exact ⟨_, SFunc.RunCut.uncut run⟩

end DovetailEthereum.Ballot
