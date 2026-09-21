import Dovetail.Consensus.Bitcoin.Arithmetic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Dovetail.Consensus.Bitcoin
open scoped BigOperators

/-- Mathematical prefix of the subsidy schedule, including height zero. -/
def subsidyPrefix (height : ℕ) : ℕ := ∑ h ∈ Finset.range height, subsidy h

theorem subsidy_epoch (epoch offset : ℕ) (he : epoch < 33) (ho : offset < halvingInterval) :
    subsidy (epoch * halvingInterval + offset) = initialSubsidy / 2 ^ epoch := by
  have hd : (epoch * halvingInterval + offset) / halvingInterval = epoch := by
    simp only [halvingInterval] at *
    omega
  simp [subsidy, hd, show ¬ epoch ≥ 64 by omega]

theorem subsidyPrefix_epochs (epochs : ℕ) (he : epochs ≤ 33) :
    subsidyPrefix (epochs * halvingInterval) =
      halvingInterval * ∑ e ∈ Finset.range epochs, initialSubsidy / 2 ^ e := by
  induction epochs with
  | zero => simp [subsidyPrefix]
  | succ e ih =>
    unfold subsidyPrefix at *
    rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
    have hh : (∑ x ∈ Finset.range halvingInterval, subsidy (e * halvingInterval + x)) =
        halvingInterval * (initialSubsidy / 2 ^ e) := by
      rw [Finset.sum_congr rfl (fun x hx => subsidy_epoch e x (by omega) (Finset.mem_range.mp hx))]
      simp
    rw [hh, Nat.mul_add]

theorem subsidyPrefix_full : subsidyPrefix (33 * halvingInterval) = scheduledSupply := by
  rw [subsidyPrefix_epochs 33 (by omega)]
  unfold scheduledSupply
  congr 1

theorem subsidyPrefix_bounded (h : ℕ) : subsidyPrefix h ≤ scheduledSupply := by
  rw [← subsidyPrefix_full]
  by_cases hh : h ≤ 33 * halvingInterval
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono hh)
  · have hsplit : h = 33 * halvingInterval + (h - 33 * halvingInterval) := by omega
    unfold subsidyPrefix
    rw [hsplit, Finset.sum_range_add]
    have hz : (∑ x ∈ Finset.range (h - 33 * halvingInterval), subsidy (33 * halvingInterval + x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      exact subsidy_eventually_zero _ (by omega)
    rw [hz, Nat.add_zero]

end Dovetail.Consensus.Bitcoin
