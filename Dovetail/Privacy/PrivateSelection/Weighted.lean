import Dovetail.AdaptivePrivacy

/-! Normalized finite weighted distributions. Normalization is proved, and both
the numerator and the data-dependent normalizer enter the likelihood bound.
Ignoring the second factor is a common incorrect exponential-mechanism proof. -/
noncomputable section
namespace Dovetail.Privacy.Weighted
open scoped BigOperators ENNReal
variable {O : Type} [Fintype O] [Nonempty O]

def total (w : O → ℝ) : ℝ := ∑ o, w o

theorem total_pos (w : O → ℝ) (positive : ∀ o, 0 < w o) : 0 < total w := by
  exact Finset.sum_pos (fun o _ => positive o) Finset.univ_nonempty

def law (w : O → ℝ) (positive : ∀ o, 0 < w o) : PMF O :=
  PMF.ofFintype (fun o => ENNReal.ofReal (w o / total w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => le_of_lt (div_pos (positive o) (total_pos w positive)))]
    rw [← Finset.sum_div]
    change ENNReal.ofReal (total w / total w) = 1
    rw [div_self (ne_of_gt (total_pos w positive))]
    simp)

@[simp] theorem law_apply (w : O → ℝ) (positive : ∀ o, 0 < w o) (o : O) :
    law w positive o = ENNReal.ofReal (w o / total w) := rfl

theorem ratio_bound (w v : O → ℝ) (wp : ∀ o, 0 < w o) (vp : ∀ o, 0 < v o)
    (factor : ℝ) (factor_nonnegative : 0 ≤ factor)
    (forward : ∀ o, w o ≤ factor * v o) (reverse : ∀ o, v o ≤ factor * w o) (o : O) :
    law w wp o ≤ ENNReal.ofReal (factor * factor) * law v vp o := by
  have norm : total v ≤ factor * total w := by
    simpa [total, Finset.mul_sum] using Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => reverse o)
  have ratio : w o / total w ≤ (factor * factor) * (v o / total v) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (total_pos w wp) (total_pos v vp)).mpr
    calc
      w o * total v ≤ (factor * v o) * (factor * total w) :=
        mul_le_mul (forward o) norm (le_of_lt (total_pos v vp)) (mul_nonneg factor_nonnegative (le_of_lt (vp o)))
      _ = factor * factor * v o * total w := by ring
  simpa only [law_apply, ENNReal.ofReal_mul (mul_nonneg factor_nonnegative factor_nonnegative)] using
    ENNReal.ofReal_le_ofReal ratio

/-- The normalizer is at least the weight of any selected reference outcome. -/
theorem atom_bound (w : O → ℝ) (positive : ∀ o, 0 < w o) (reference o : O) (factor : ℝ)
    (bound : w o ≤ factor * w reference) : law w positive o ≤ ENNReal.ofReal factor := by
  have sum : w reference ≤ total w := Finset.single_le_sum (fun j _ => le_of_lt (positive j)) (Finset.mem_univ _)
  have nonnegative : 0 ≤ factor := by
    have : 0 < factor * w reference := lt_of_lt_of_le (positive o) bound
    exact le_of_lt ((mul_pos_iff_of_pos_right (positive reference)).mp this)
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (total_pos w positive)).mpr
  exact bound.trans (mul_le_mul_of_nonneg_left sum nonnegative)
end Dovetail.Privacy.Weighted
