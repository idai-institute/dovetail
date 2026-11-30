import DovetailEthereum.Ballot.Cert
import Blanc.Lift.InvWalkWorld
import Blanc.CommonProofs.Walk

/-! A checked control-flow condition that every successful path needs a dynamic frame. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem log_nonstatic {environment : Sevm} {before after : Devm} {n : Fin 5}
    (execution : Ninst.Run environment before (.reg (.log n)) after) :
    environment.isStatic = false := by
  obtain ⟨_, run⟩ := of_run_reg execution
  simp only [Rinst.run, Rinst.runCore] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Except.bind_eq_ok run
  obtain ⟨⟨_, _⟩, _, run⟩ := Except.bind_eq_ok run
  obtain ⟨⟨_, _⟩, _, run⟩ := Except.bind_eq_ok run
  obtain ⟨_, _, run⟩ := Except.bind_eq_ok run
  obtain ⟨_, dynamic, _⟩ := Except.bind_eq_ok run
  unfold assertDynamic Except.assert at dynamic
  split at dynamic
  · rename_i enabled
    simpa only [Bool.not_eq_eq_eq_not, Bool.not_true] using enabled
  · simp only [reduceCtorEq] at dynamic

/-- An opcode whose successful execution requires a non-static frame. -/
def dynamicInstruction : Ninst → Bool
  | .reg .sstore => true
  | .reg (.log _) => true
  | _ => false

private theorem instruction_nonstatic {environment : Sevm} {before after : Devm} {instruction : Ninst}
    (checked : dynamicInstruction instruction = true)
    (execution : Ninst.Run environment before instruction after) : environment.isStatic = false := by
  cases instruction with
  | reg operation =>
      cases operation <;> simp only [dynamicInstruction, Bool.false_eq_true] at checked
      all_goals first
        | exact of_run_sstore_not_static execution
        | exact log_nonstatic execution
  | _ => simp [dynamicInstruction] at checked

/-- Every successful terminal path must cross a dynamic instruction, assuming
the listed entry points have the same property. Reversion has no successful path. -/
def requiresDynamic (entries : List Nat) : SFunc → Bool
  | .branch first second => requiresDynamic entries first && requiresDynamic entries second
  | .branchTo first target => requiresDynamic entries first && decide (target ∈ entries)
  | .last terminal => decide (terminal = .revert)
  | .next instruction tail => dynamicInstruction instruction || requiresDynamic entries tail
  | .dest tail => requiresDynamic entries tail
  | .jump target => decide (target ∈ entries)
  | .callNext target _ => decide (target ∈ entries)
  | .ret => false
  | .pcAt _ tail => requiresDynamic entries tail
  | .undefined => true

/-- Every listed target satisfies the checked dynamic-path condition. -/
def DynamicSet (program : List SFunc) (entries : List Nat) : Bool :=
  entries.all fun entry => match program[entry]? with
    | some body => requiresDynamic entries body
    | none => false

/-- The Boolean dynamic-path checker is sound for actual structured executions. -/
theorem run_nonstatic {program : List SFunc} {entries : List Nat}
    (closed : DynamicSet program entries = true)
    {environment : Sevm} {before : Devm} {body : SFunc} {outcome : Outcome}
    (checked : requiresDynamic entries body = true)
    (execution : SFunc.Run program environment before body outcome) : environment.isStatic = false := by
  have target : ∀ {index body}, index ∈ entries → program[index]? = some body →
      requiresDynamic entries body = true := by
    intro index body member lookup
    have entry := List.all_eq_true.mp closed index member
    simpa only [lookup] using entry
  induction execution with
  | zero _ _ _ ih =>
      simp only [requiresDynamic, Bool.and_eq_true] at checked
      exact ih checked.1
  | succ _ _ _ _ _ ih =>
      simp only [requiresDynamic, Bool.and_eq_true] at checked
      exact ih checked.2
  | toZero _ _ _ ih =>
      simp only [requiresDynamic, Bool.and_eq_true] at checked
      exact ih checked.1
  | toSucc _ _ _ lookup _ _ ih =>
      simp only [requiresDynamic, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact ih (target checked.2 lookup)
  | last step =>
      have reverted := of_decide_eq_true checked
      subst reverted
      exact (Linst.not_run_revert_ok step).elim
  | next step _ ih =>
      simp only [requiresDynamic, Bool.or_eq_true] at checked
      rcases checked with dynamic | rest
      · exact instruction_nonstatic dynamic step
      · exact ih rest
  | dest _ _ ih => exact ih checked
  | jump _ lookup _ _ ih => exact ih (target (of_decide_eq_true checked) lookup)
  | ret _ _ => simp [requiresDynamic] at checked
  | callHalt _ lookup _ _ ih => exact ih (target (of_decide_eq_true checked) lookup)
  | callRet _ lookup _ _ _ ih _ => exact ih (target (of_decide_eq_true checked) lookup)
  | pcAt _ _ _ ih => exact ih checked

/-- Every successful internal attest call runs in a non-static frame. -/
theorem attest_internal_nonstatic {environment : Sevm} {before : Devm} {outcome : Outcome}
    (execution : SFunc.Run cert.prog environment before t_0204_c35 outcome) :
    environment.isStatic = false :=
  run_nonstatic (program := cert.prog) (body := t_0204_c35) (entries := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 35, 36, 37])
    (by decide +kernel) (by decide +kernel) execution

end DovetailEthereum.Ballot
