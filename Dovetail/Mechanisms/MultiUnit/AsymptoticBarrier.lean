import Dovetail.Mechanisms.MultiUnit.RangeBarrier
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! The finite adaptive-query lower bound excludes a uniform polynomial in log m
for maximal-in-range mechanisms. The unrestricted existence question remains open. -/
noncomputable section
namespace Dovetail.Mechanisms.MultiUnit
open Filter Topology

private theorem shifted_polynomial_lt_pow (C d : ℕ) :
    ∃ k : ℕ, C * (k + 3) ^ d + 3 < 2 ^ k := by
  let a := C * 4 ^ d + 3
  have limit : Tendsto (fun k : ℕ => (a : ℝ) * ((k : ℝ) ^ d / (2 : ℝ) ^ k))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt d
      (by norm_num : (1 : ℝ) < 2)).const_mul (a : ℝ)
  have small := limit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨k, hk, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and small).exists
  have real_bound : (a : ℝ) * (k : ℝ) ^ d < (2 : ℝ) ^ k := by
    apply (div_lt_one (by positivity : (0 : ℝ) < 2 ^ k)).mp
    simpa only [mul_div_assoc] using hsmall
  have bound : a * k ^ d < 2 ^ k := by exact_mod_cast real_bound
  have one : 1 ≤ k ^ d := Nat.one_le_pow d k hk
  have shift : (k + 3) ^ d ≤ 4 ^ d * k ^ d := by
    calc
      (k + 3) ^ d ≤ (4 * k) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 4 ^ d * k ^ d := Nat.mul_pow _ _ _
  refine ⟨k, lt_of_le_of_lt ?_ bound⟩
  calc
    C * (k + 3) ^ d + 3 ≤ C * (4 ^ d * k ^ d) + 3 * k ^ d := by
      exact Nat.add_le_add (Nat.mul_le_mul_left C shift) (by omega)
    _ = a * k ^ d := by dsimp [a]; ring

/-- Every fixed polynomial query budget in the binary size eventually falls
below the proved linear lower bound. No fixed-size experiment supplies this step. -/
theorem exists_size_exceeding_budget (C d : ℕ) :
    ∃ m : ℕ, queryBudget C d 2 m + 2 < m := by
  obtain ⟨k, hk⟩ := shifted_polynomial_lt_pow C d
  have positive : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by omega)
  let m := 2 ^ k - 1
  have log : Nat.log2 (m + 1) = k := by
    dsimp [m]
    rw [Nat.sub_add_cancel positive, Nat.log2_eq_log_two, Nat.log_pow (by omega)]
  refine ⟨m, ?_⟩
  unfold queryBudget
  rw [log]
  have size : 2 + k + 1 = k + 3 := by omega
  rw [size]
  dsimp [m]
  omega

/-- Restricted impossibility theorem: not `¬ BetterThanHalfExists`.
Only families whose allocation exactly maximizes a report-independent range
are excluded. Truthfulness is neither assumed nor substituted for that condition. -/
theorem no_polynomial_maximalInRange :
    ¬ ∃ (α : ℝ), 1 / 2 < α ∧ ∃ (C d : ℕ),
      ∃ (program : (m : ℕ) → Query.Program (ValueQuestion 2 m) ℝ
        (Outcome 2 m) (queryBudget C d 2 m)),
      ∀ m, Approximates (fun v => (induced (program m) v).allocation) α ∧
        MaximalInRange (fun v => (induced (program m) v).allocation) := by
  rintro ⟨α, better, C, d, program, properties⟩
  obtain ⟨m, too_small⟩ := exists_size_exceeding_budget C d
  have lower := maximalInRange_budget_bound (program m) better
    (properties m).1 (properties m).2
  omega

end Dovetail.Mechanisms.MultiUnit
