import Dovetail.Refinement.Stuttering

/-! Fairness is an explicit guarantee of recurring abstract advances. This is
weaker than a fixed retry bound and still excludes infinite internal stuttering. -/
noncomputable section
namespace Dovetail.StutteringSimulation
variable {C A : Type} {cInit : C → Prop} {cStep : C → C → Prop}
  {aInit : A → Prop} {aStep : A → A → Prop}
  (R : StutteringSimulation cInit cStep aInit aStep)

theorem progress_of_fair {ρ : Trace C} (execution : Temporal.Execution cInit cStep ρ)
    (fair : ∀ start, ∃ offset,
      aStep (R.project (ρ (start + offset))) (R.project (ρ (start + offset + 1)))) :
    R.Progress ρ := by
  classical
  intro start
  let offset := Nat.find (fair start)
  have advance : aStep (R.project (ρ (start + offset))) (R.project (ρ (start + offset + 1))) := Nat.find_spec (fair start)
  have flat : ∀ k ≤ offset, R.project (ρ (start + k)) = R.project (ρ start) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have notStep := Nat.find_min (fair start) (show k < offset by omega)
      have same := (R.step _ _ (execution.2 (start + k))).resolve_left notStep
      exact same.trans (ih (by omega))
  refine ⟨start + offset + 1, by omega, ?_, ?_⟩
  · intro t ht ht'
    have h := flat (t - start) (by omega)
    simpa only [Nat.add_sub_of_le ht] using h
  · simpa only [flat offset le_rfl] using advance

/-- The rank bounds internal rounds to the next abstract event. This can be
combined with a per-round work/byte charge, without identifying abstract calls
with physical machine work. -/
theorem Ranked.cost_to_advance
    (S : Ranked (cInit := cInit) (cStep := cStep) (aInit := aInit) (aStep := aStep))
    {ρ : Trace C} (execution : Temporal.Execution cInit cStep ρ) (start costPerRound : ℕ) :
    ∃ finish, S.toStutteringSimulation.Advance ρ start finish ∧
      (finish - start) * costPerRound ≤ (S.rank (ρ start) + 1) * costPerRound := by
  obtain ⟨finish, advance, bound⟩ := S.advance execution start
  exact ⟨finish, advance, Nat.mul_le_mul_right _ (by omega)⟩
end Dovetail.StutteringSimulation
