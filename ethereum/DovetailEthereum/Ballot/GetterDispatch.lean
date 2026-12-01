import DovetailEthereum.Ballot.GetterTypes
import DovetailEthereum.Ballot.Dispatch

/-! Every non-attest successful dispatch enters its unique public getter. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private def GetterReached (environment : Sevm) (before after : Devm)
    (memory : Mem) (selector : B256) : Prop :=
  ∃ getter : Getter, ∃ gas, selector = getter.selector ∧
    SFunc.Run cert.prog environment (St before [selector] memory gas) getter.entry (.halted after)

private theorem low_getters {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {selector : B256}
    (execution : SFunc.Run cert.prog environment
      (St before [selector] memory gas) t_0071_c0 (.halted after)) :
    GetterReached environment before after memory selector := by
  have run := SFunc.Run.cut execution
  unfold t_0071_c0 at run
  winv 5 at run
  rcases ric_branchTo (by simp) (show cert.prog[44]? = some t_00b9_c44 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.participant 0, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_007d_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[45]? = some t_00e9_c45 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.choices, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_0088_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[46]? = some t_010f_c46 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.signed 1, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_0093_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[47]? = some t_0132_c47 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.specification, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_009e_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[48]? = some t_0149_c48 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.signed 2, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_00a9_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[49]? = some t_015d_c49 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.winningChoice, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim

private theorem last_getters {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {selector : B256}
    (execution : SFunc.Run cert.prog environment
      (St before [selector] memory gas) t_004c_c0 (.halted after)) :
    GetterReached environment before after memory selector := by
  have run := SFunc.Run.cut execution
  unfold t_004c_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[41]? = some t_0190_c41 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.participant 2, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_0057_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[42]? = some t_01a3_c42 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.participant 1, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_0062_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[43]? = some t_01b6_c43 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.signed 0, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim

private theorem high_getters {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {selector : B256}
    (other : selector ≠ (0xd1143450 : B256))
    (execution : SFunc.Run cert.prog environment
      (St before [selector] memory gas) t_002b_c0 (.halted after)) :
    GetterReached environment before after memory selector := by
  have run := SFunc.Run.cut execution
  unfold t_002b_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[38]? = some t_016a_c38 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.root, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_0036_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[39]? = some t_0173_c39 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact ⟨.finalized, _, (B256.eq_of_eqCheck_ne_zero selected).symm, SFunc.RunCut.uncut run⟩
  unfold t_0041_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[40]? = some t_017b_c40 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, run⟩
  swap
  · exact (other (B256.eq_of_eqCheck_ne_zero selected).symm).elim
  exact last_getters (SFunc.RunCut.uncut run)

private theorem runtime_getter_reached {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (other : Sevm.selector environment ≠ (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) :
    GetterReached environment before after
      (before.memory.write 64 (128 : B256).toBytes) (Sevm.selector environment) := by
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
      (Bytes.toB256 [224]).toNat = Sevm.selector environment := rfl
  rw [selected] at run
  winv 4 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · exact high_getters other (SFunc.RunCut.uncut run)
  · exact low_getters (SFunc.RunCut.uncut run)

/-- A successful public call with a getter selector enters exactly that getter's recovered tree. -/
theorem getter_dispatch (getter : Getter) {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (selector : Sevm.selector environment = getter.selector)
    (execution : Exec 0 environment before (.ok after)) :
    ∃ gas, SFunc.Run cert.prog environment
      (St before [getter.selector] (before.memory.write 64 (128 : B256).toBytes) gas)
      getter.entry (.halted after) := by
  have other : Sevm.selector environment ≠ (0xd1143450 : B256) := by
    rw [selector]
    exact getter.selector_ne_attest
  obtain ⟨found, gas, selected, run⟩ := runtime_getter_reached codeMatches emptyStack other execution
  have same := Getter.selector_injective (selector.symm.trans selected)
  subst found
  rw [selector] at run
  exact ⟨gas, run⟩

end DovetailEthereum.Ballot
