import Dovetail.Mechanisms.Sealed

/-! Normalize away a participant's overwritten report before finite checking.
This avoids enumerating irrelevant old values without restricting deviations. -/
namespace Dovetail.Mechanisms.FiniteReports

theorem update_zero {A : Type} (r : Fin 3 → A) (a : A) :
    Function.update r 0 a = ![a, r 1, r 2] := by
  funext j; fin_cases j <;> simp [Function.update_apply]

theorem update_one {A : Type} (r : Fin 3 → A) (a : A) :
    Function.update r 1 a = ![r 0, a, r 2] := by
  funext j; fin_cases j <;> simp [Function.update_apply]

theorem update_two {A : Type} (r : Fin 3 → A) (a : A) :
    Function.update r 2 a = ![r 0, r 1, a] := by
  funext j; fin_cases j <;> simp [Function.update_apply]

theorem dominance_three {Private Report : Type}
    (utility : Private → (Fin 3 → Option Report) → Fin 3 → ℚ) (truth : Private → Option Report)
    (h0 : ∀ p a b d, utility p ![d,a,b] 0 ≤ utility p ![truth p,a,b] 0)
    (h1 : ∀ p a b d, utility p ![a,d,b] 1 ≤ utility p ![a,truth p,b] 1)
    (h2 : ∀ p a b d, utility p ![a,b,d] 2 ≤ utility p ![a,b,truth p] 2) :
    ∀ p r i d, utility p (Function.update r i d) i ≤ utility p (Function.update r i (truth p)) i := by
  intro p r i d
  fin_cases i
  · change utility p (Function.update r 0 d) 0 ≤ utility p (Function.update r 0 (truth p)) 0
    rw [update_zero, update_zero]
    exact h0 p (r 1) (r 2) d
  · change utility p (Function.update r 1 d) 1 ≤ utility p (Function.update r 1 (truth p)) 1
    rw [update_one, update_one]
    exact h1 p (r 0) (r 2) d
  · change utility p (Function.update r 2 d) 2 ≤ utility p (Function.update r 2 (truth p)) 2
    rw [update_two, update_two]
    exact h2 p (r 0) (r 1) d
end Dovetail.Mechanisms.FiniteReports
