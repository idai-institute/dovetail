import Dovetail.Refinement

/-! Stuttering simulation distinguishes state preservation from progress.
A decreasing rank produces an infinite abstract execution and bounded stretches
of internal work. A supplied fair-progress witness can replace that rank.
Neither a state projection nor finite trace agreement alone proves liveness. -/
noncomputable section
namespace Dovetail

structure StutteringSimulation {C A : Type} (cInit : C → Prop) (cStep : C → C → Prop)
    (aInit : A → Prop) (aStep : A → A → Prop) where
  project : C → A
  initial : ∀ c, cInit c → aInit (project c)
  step : ∀ c d, cStep c d → aStep (project c) (project d) ∨ project d = project c

namespace StutteringSimulation
variable {C A : Type} {cInit : C → Prop} {cStep : C → C → Prop}
  {aInit : A → Prop} {aStep : A → A → Prop}
  (R : StutteringSimulation cInit cStep aInit aStep)

/-- Safety tolerates arbitrary internal stuttering. -/
theorem invariant {I : A → Prop} (initial : ∀ s, aInit s → I s)
    (step : ∀ s t, I s → aStep s t → I t)
    {ρ : Trace C} (execution : Temporal.Execution cInit cStep ρ) :
    Temporal.Always (I ∘ R.project) ρ := by
  apply Temporal.invariant (fun c hc => initial _ (R.initial c hc)) _ execution
  intro c d hc hd
  rcases R.step c d hd with ha | same
  · exact step _ _ hc ha
  · simpa only [same] using hc

/-- One finite stretch of internal work followed by an abstract transition. -/
def Advance (ρ : Trace C) (start finish : ℕ) : Prop :=
  start < finish ∧
  (∀ t, start ≤ t → t < finish → R.project (ρ t) = R.project (ρ start)) ∧
  aStep (R.project (ρ start)) (R.project (ρ finish))

/-- Progress witnesses may be established from a scheduler fairness theorem.
They are required at every concrete time, not just at the initial state. -/
def Progress (ρ : Trace C) : Prop := ∀ start, ∃ finish, R.Advance ρ start finish

structure Ranked extends StutteringSimulation cInit cStep aInit aStep where
  rank : C → ℕ
  progress : ∀ c d, cStep c d →
    aStep (project c) (project d) ∨ (project d = project c ∧ rank d < rank c)

theorem Ranked.advance (S : Ranked (cInit := cInit) (cStep := cStep)
    (aInit := aInit) (aStep := aStep)) {ρ : Trace C}
    (execution : Temporal.Execution cInit cStep ρ) (start : ℕ) :
    ∃ finish, S.toStutteringSimulation.Advance ρ start finish ∧
      finish ≤ start + S.rank (ρ start) + 1 := by
  generalize hr : S.rank (ρ start) = rank
  induction rank using Nat.strong_induction_on generalizing start with
  | h rank ih =>
    rcases S.progress _ _ (execution.2 start) with step | ⟨same, smaller⟩
    · refine ⟨start + 1, ⟨by omega, ?_, step⟩, by omega⟩
      intro t ht ht'
      have : t = start := by omega
      subst t
      rfl
    · obtain ⟨finish, ⟨later, flat, step⟩, bound⟩ :=
        ih (S.rank (ρ (start + 1))) (by omega) (start + 1) rfl
      refine ⟨finish, ⟨by omega, ?_, ?_⟩, by omega⟩
      · intro t ht ht'
        by_cases eq : t = start
        · subst t; rfl
        · exact (flat t (by omega) ht').trans same
      · simpa only [same] using step

theorem Ranked.progress_on (S : Ranked (cInit := cInit) (cStep := cStep)
    (aInit := aInit) (aStep := aStep)) {ρ : Trace C}
    (execution : Temporal.Execution cInit cStep ρ) : S.toStutteringSimulation.Progress ρ :=
  fun start => let ⟨finish, advance, _⟩ := S.advance execution start; ⟨finish, advance⟩

variable {R}
def indices {ρ : Trace C} (progress : R.Progress ρ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => (progress (indices progress t)).choose

theorem indices_advance {ρ : Trace C} (progress : R.Progress ρ) (t : ℕ) :
    R.Advance ρ (indices progress t) (indices progress (t + 1)) :=
  (progress (indices progress t)).choose_spec

theorem indices_strict {ρ : Trace C} (progress : R.Progress ρ) :
    StrictMono (indices progress) :=
  strictMono_nat_of_lt_succ (fun t => (indices_advance progress t).1)

theorem indices_unbounded {ρ : Trace C} (progress : R.Progress ρ) (t : ℕ) :
    t ≤ indices progress t := (indices_strict progress).id_le t

/-- An actual infinite abstract execution is constructed, not postulated. -/
theorem execution {ρ : Trace C} (concrete : Temporal.Execution cInit cStep ρ)
    (progress : R.Progress ρ) :
    Temporal.Execution aInit aStep (fun t => R.project (ρ (indices progress t))) :=
  ⟨R.initial _ concrete.1, fun t => (indices_advance progress t).2.2⟩

theorem eventually {ρ : Trace C} (progress : R.Progress ρ) {P : A → Prop}
    (h : Temporal.Eventually P (fun t => R.project (ρ (indices progress t)))) :
    Temporal.Eventually (P ∘ R.project) ρ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨indices progress t, ht⟩

/-- Liveness at every concrete time uses the flat segments, including requests
that occur between abstract steps. -/
theorem leadsTo {ρ : Trace C} (progress : R.Progress ρ) {P Q : A → Prop}
    (h : Temporal.LeadsTo P Q (fun t => R.project (ρ (indices progress t)))) :
    Temporal.LeadsTo (P ∘ R.project) (Q ∘ R.project) ρ := by
  intro t ht
  have existsAbove : ∃ k, t < indices progress k :=
    ⟨t + 1, lt_of_lt_of_le (by omega) (indices_unbounded progress (t + 1))⟩
  let k := Nat.find existsAbove
  have above : t < indices progress k := Nat.find_spec existsAbove
  have positive : 0 < k := by
    by_contra hn
    have eq : k = 0 := by omega
    simp only [eq, indices] at above
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [hj] at above
  have below : indices progress j ≤ t := by
    have no : ¬ t < indices progress j := Nat.find_min existsAbove
      (show j < Nat.find existsAbove from by change j < k; omega)
    exact Nat.le_of_not_gt no
  have flat := (indices_advance progress j).2.1 t below above
  obtain ⟨u, hu, result⟩ := h j (by simpa only [Function.comp_apply, flat] using ht)
  by_cases equal : u = j
  · subst u
    exact ⟨t, le_rfl, by simpa only [Function.comp_apply, flat] using result⟩
  · exact ⟨indices progress u, le_of_lt (above.trans_le ((indices_strict progress).monotone
      (by omega))), result⟩
end StutteringSimulation
end Dovetail
