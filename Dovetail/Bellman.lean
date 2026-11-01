import Dovetail.GameTheory
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Dovetail
open scoped BigOperators

/-- A finite stochastic decision problem, e.g. one player's deviations with the
    other controllers fixed. For history-dependent strategies use augmented states
    carrying the relevant history; an omniscient-state bound remains a sound upper
    bound for an observation-restricted deviator, but may be conservative. -/
structure DecisionProblem (S Action : Type) [Fintype S] where
  transition : S → Action → S → ℝ
  nonnegative : ∀ s a t, 0 ≤ transition s a t
  normalized : ∀ s a, ∑ t, transition s a t = 1
  reward : S → Action → ℝ
  terminal : S → ℝ

namespace DecisionProblem
variable {S Action : Type} [Fintype S] [Fintype Action]
  (D : DecisionProblem S Action)

structure Policy (_D : DecisionProblem S Action) where
  probability : ℕ → S → Action → ℝ
  nonnegative : ∀ n s a, 0 ≤ probability n s a
  normalized : ∀ n s, ∑ a, probability n s a = 1

def value (π : D.Policy) : ℕ → S → ℝ
  | 0, s => D.terminal s
  | n + 1, s => ∑ a, π.probability n s a *
      (D.reward s a + ∑ t, D.transition s a t * value π n t)

/-- Local Bellman inequalities are a certificate for a global upper bound
    on every randomized policy in this finite decision model. -/
theorem bellman_upper (V : ℕ → S → ℝ)
    (base : ∀ s, D.terminal s ≤ V 0 s)
    (step : ∀ n s a, D.reward s a + ∑ t, D.transition s a t * V n t ≤ V (n + 1) s)
    (π : D.Policy) : ∀ n s, D.value π n s ≤ V n s := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
      intro s
      calc
        D.value π (n + 1) s ≤ ∑ a, π.probability n s a * V (n + 1) s := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (π.nonnegative n s a)
          apply le_trans _ (step n s a)
          apply add_le_add_right
          exact Finset.sum_le_sum (fun t _ =>
            mul_le_mul_of_nonneg_left (ih t) (D.nonnegative s a t))
        _ = V (n + 1) s := by rw [← Finset.sum_mul, π.normalized, one_mul]

end DecisionProblem
end Dovetail
