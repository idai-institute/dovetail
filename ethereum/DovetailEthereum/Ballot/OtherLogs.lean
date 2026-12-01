import DovetailEthereum.LogPreserving
import DovetailEthereum.Ballot.Arbitrary
import DovetailEthereum.Ballot.Creation.Lift

/-! Log preservation for getters and creation, outside the attestation event path. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

/-- The getter entry set contains only instructions that preserve logs. -/
theorem views_log_preserving : ClosedEntrySet LogPreserving.tree cert.prog viewEntries = true := by
  decide +kernel

/-- Every successful getter-entry execution preserves its entry logs. -/
theorem view_preserves_logs {index : Nat} {entry : SFunc} {environment : Sevm}
    {before : Devm} {outcome : Outcome} (member : index ∈ viewEntries)
    (lookup : cert.prog[index]? = some entry)
    (execution : SFunc.Run cert.prog environment before entry outcome) :
    outcome.devm.logs = before.logs := by
  have checked := ClosedEntrySet.lookup views_log_preserving member lookup
  exact LogPreserving.run_logs views_log_preserving checked.1 checked.2 execution

/-- Every successful call with a different selector preserves the entire log list. -/
theorem runtime_other_preserves_logs {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (other : Sevm.selector environment ≠ (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) : after.logs = before.logs := by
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
  winv 8 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact LogPreserving.run_logs (entries := viewEntries) views_log_preserving
      (by decide +kernel) (by decide +kernel) (SFunc.RunCut.uncut run)
  unfold t_002b_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[38]? = some t_016a_c38 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact view_preserves_logs (by decide +kernel : 38 ∈ viewEntries) rfl (SFunc.RunCut.uncut run)
  unfold t_0036_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[39]? = some t_0173_c39 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact view_preserves_logs (by decide +kernel : 39 ∈ viewEntries) rfl (SFunc.RunCut.uncut run)
  unfold t_0041_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[40]? = some t_017b_c40 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, _⟩
  · exact LogPreserving.run_logs (entries := viewEntries) views_log_preserving
      (by decide +kernel) (by decide +kernel) (SFunc.RunCut.uncut run)
  · have same := B256.eq_of_eqCheck_ne_zero selected
    exact (other same.symm).elim

namespace Creation

/-- Every recovered constructor entry preserves logs and references only admitted entries. -/
theorem creation_log_preserving : ClosedEntrySet LogPreserving.tree cert.prog (List.range cert.prog.length) = true := by
  decide +kernel

/-- Successful execution of the exact approved creation input emits no constructor events. -/
theorem constructor_preserves_logs (config : Dovetail.Ethereum.Ballot.Config)
    {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = inputCode config)
    (execution : Exec 0 environment before (.ok after)) : after.logs = before.logs := by
  obtain ⟨entry, lookup, run⟩ := constructor_lift config codeMatches execution
  have checked := ClosedEntrySet.lookup creation_log_preserving (by decide +kernel : 0 ∈ List.range cert.prog.length) lookup
  exact LogPreserving.run_logs creation_log_preserving checked.1 checked.2 run

end Creation
end DovetailEthereum.Ballot
