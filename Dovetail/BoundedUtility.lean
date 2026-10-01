import Dovetail.Utility

noncomputable section
namespace Dovetail.Probability
open scoped ENNReal

theorem pmf_weights {X : Type} (p : PMF X) : HasSum (fun x => (p x).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (f := fun x => p x) (by simp : (∑' x, p x) ≠ ∞)
  convert h using 1
  rw [← ENNReal.tsum_toReal_eq (fun x => p.apply_ne_top x), p.tsum_coe]
  simp

/-- Bounded physical terminal utilities have a well-defined expectation for every
    PMF, even when the history/controller-memory space is not finite. -/
theorem bounded_summable {X : Type} (p : PMF X) (u : X → ℝ) (bound : ℝ)
    (bounded : ∀ x, |u x| ≤ bound) : Summable (fun x => (p x).toReal * u x) := by
  apply Summable.of_norm_bounded (fun x => (p x).toReal * bound) ((pmf_weights p).summable.mul_right bound)
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (bounded x) ENNReal.toReal_nonneg

theorem expectation_upper {X : Type} (p : PMF X) (u : X → ℝ)
    (integrable : Summable (fun x => (p x).toReal * u x)) (bound : ℝ)
    (upper : ∀ x ∈ p.support, u x ≤ bound) : expectation p u integrable ≤ bound := by
  unfold expectation
  calc
    _ ≤ ∑' x, (p x).toReal * bound := by
      apply integrable.tsum_le_tsum _ ((pmf_weights p).summable.mul_right bound)
      intro x
      by_cases hx : p x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left (upper x ((PMF.mem_support_iff p x).mpr hx)) ENNReal.toReal_nonneg
    _ = bound := by rw [tsum_mul_right, (pmf_weights p).tsum_eq, one_mul]

theorem expectation_of_constant_support {X : Type} (p : PMF X) (u : X → ℝ)
    (integrable : Summable (fun x => (p x).toReal * u x)) (value : ℝ)
    (constant : ∀ x ∈ p.support, u x = value) : expectation p u integrable = value := by
  unfold expectation
  calc
    _ = ∑' x, (p x).toReal * value := by
      apply tsum_congr
      intro x
      by_cases hx : p x = 0
      · simp [hx]
      · rw [constant x ((PMF.mem_support_iff p x).mpr hx)]
    _ = value := by rw [tsum_mul_right, (pmf_weights p).tsum_eq, one_mul]
end Dovetail.Probability
