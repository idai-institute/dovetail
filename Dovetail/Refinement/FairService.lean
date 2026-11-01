import Dovetail.Refinement.FairStuttering

/-! Fair recovery need not assume successful commits. Infinitely many ordinary
service steps suffice when each internal service step decreases a natural rank.
Arbitrarily long finite pauses/crashes are allowed between service steps. -/
noncomputable section
namespace Dovetail.StutteringSimulation.Ranked
variable {C A : Type} {cInit : C → Prop} {cStep : C → C → Prop}
  {aInit : A → Prop} {aStep : A → A → Prop}
  (S : StutteringSimulation.Ranked (cInit := cInit) (cStep := cStep)
    (aInit := aInit) (aStep := aStep))

def paused : StutteringSimulation cInit (fun s t => cStep s t ∨ t = s) aInit aStep where
  project := S.project
  initial := S.initial
  step s t h := h.elim (S.step s t) (fun eq => Or.inr (congrArg S.project eq))

@[simp] theorem paused_project : S.paused.project = S.project := rfl

theorem progress_when_serviced {ρ : Trace C}
    (execution : Temporal.Execution cInit (fun s t => cStep s t ∨ t = s) ρ)
    (fair : ∀ start, ∃ offset, cStep (ρ (start + offset)) (ρ (start + offset + 1))) :
    S.paused.Progress ρ := by
  classical
  intro start
  generalize hr : S.rank (ρ start) = rank
  induction rank using Nat.strong_induction_on generalizing start with
  | h rank ih =>
    let offset := Nat.find (fair start)
    have served : cStep (ρ (start + offset)) (ρ (start + offset + 1)) := Nat.find_spec (fair start)
    have flat : ∀ k ≤ offset, ρ (start + k) = ρ start := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have notService := Nat.find_min (fair start) (show k < offset by omega)
        have same := (execution.2 (start + k)).resolve_left notService
        exact same.trans (ih (by omega))
    have before := flat offset le_rfl
    rcases S.progress _ _ served with abstract | ⟨same, smaller⟩
    · refine ⟨start + offset + 1, by omega, ?_, ?_⟩
      · intro t ht ht'
        have equal := flat (t - start) (by omega)
        simpa only [Nat.add_sub_of_le ht, paused_project] using congrArg S.project equal
      · simpa only [paused, before] using abstract
    · rw [before] at same smaller
      obtain ⟨finish, later, laterFlat, advance⟩ :=
        ih (S.rank (ρ (start + offset + 1))) (by omega) (start + offset + 1) rfl
      refine ⟨finish, by omega, ?_, ?_⟩
      · intro t ht ht'
        by_cases earlier : t < start + offset + 1
        · have equal := flat (t - start) (by omega)
          simpa only [Nat.add_sub_of_le ht, paused_project] using congrArg S.project equal
        · exact (laterFlat t (by omega) ht').trans same
      · simpa only [paused, same] using advance
end Dovetail.StutteringSimulation.Ranked
