import Dovetail.Privacy.PrivateSelection.Queries

/-! Rational-base exponential sampling. Multiplying by the public denominator^N
turns every weight into an integer, allowing small positive epsilon with exact
arithmetic. No floating-point exponential or probability rounding is trusted. -/
namespace Dovetail.Privacy.PrivateSelection
open scoped BigOperators ENNReal
variable {k N : ℕ} {Record : Type} [NeZero k]

structure Tuning where
  numerator : ℕ
  denominator : ℕ
  denominator_positive : 0 < denominator
  ordered : denominator ≤ numerator
  deriving Repr

noncomputable def Tuning.base (t : Tuning) : ℝ := (t.numerator : ℝ) / t.denominator

theorem Tuning.base_pos (t : Tuning) : 0 < t.base := by
  apply div_pos
  · exact_mod_cast lt_of_lt_of_le t.denominator_positive t.ordered
  · exact_mod_cast t.denominator_positive

theorem Tuning.base_ge_one (t : Tuning) : 1 ≤ t.base := by
  apply (le_div_iff₀ (show (0 : ℝ) < t.denominator by exact_mod_cast t.denominator_positive)).mpr
  simpa using (Nat.cast_le.mpr t.ordered : (t.denominator : ℝ) ≤ t.numerator)

noncomputable def Tuning.epsilon (t : Tuning) : ℝ := 2 * Real.log t.base

def rationalWeights (t : Tuning) (query : Query Record k) (input : Database N Record) (o : Fin k) : ℕ :=
  t.numerator ^ score query input o * t.denominator ^ (N - score query input o)

omit [NeZero k] in
theorem rationalWeights_positive (t : Tuning) (query : Query Record k) (input : Database N Record) (o : Fin k) :
    0 < rationalWeights t query input o := by
  have hn : 0 < t.numerator := lt_of_lt_of_le t.denominator_positive t.ordered
  exact mul_pos (pow_pos hn _) (pow_pos t.denominator_positive _)

noncomputable def rationalAnswer (t : Tuning) (query : Query Record k) (input : Database N Record) : PMF (Fin k) :=
  sampled (rationalWeights t query input) (rationalWeights_positive t query input)

omit [NeZero k] in
theorem rationalWeights_eq (t : Tuning) (query : Query Record k) (input : Database N Record) (o : Fin k) :
    (rationalWeights t query input o : ℝ) =
      (t.denominator : ℝ) ^ N * weights (fun x j => (score query x j : ℝ)) (Real.log t.base) input o := by
  have nonzero : (t.denominator : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast t.denominator_positive)
  have powers : (t.denominator : ℝ) ^ N =
      (t.denominator : ℝ) ^ score query input o * (t.denominator : ℝ) ^ (N - score query input o) := by
    rw [← pow_add, Nat.add_sub_of_le (score_bounded query input o)]
  simp only [rationalWeights, Nat.cast_mul, Nat.cast_pow, weights]
  rw [mul_comm (Real.log t.base), Real.exp_nat_mul, Real.exp_log t.base_pos, Tuning.base, div_pow, powers]
  field_simp [nonzero]

theorem rational_exact (t : Tuning) (query : Query Record k) (input : Database N Record) :
    rationalAnswer t query input = release (fun x o => (score query x o : ℝ)) (Real.log t.base) input := by
  ext o
  rw [rationalAnswer, sampled_exact, integerLaw, Weighted.law_apply, release]
  erw [Weighted.law_apply]
  have total_eq : Weighted.total (fun j => ((rationalWeights t query input j : ℕ) : ℝ)) =
      (t.denominator : ℝ) ^ N * Weighted.total (weights (fun x j => (score query x j : ℝ)) (Real.log t.base) input) := by
    simp only [Weighted.total, rationalWeights_eq, Finset.mul_sum]
  rw [rationalWeights_eq, total_eq, mul_div_mul_left]
  exact pow_ne_zero _ (ne_of_gt (by exact_mod_cast t.denominator_positive))

theorem rational_privacy (t : Tuning) (query : Query Record k) :
    Properties.DifferentialPrivacy t.epsilon 0 (adjacent (N := N)) (rationalAnswer t query) := by
  have same : rationalAnswer (N := N) t query =
      release (fun x o => (score query x o : ℝ)) (Real.log t.base) := funext (rational_exact t query)
  rw [same]
  simpa only [Tuning.epsilon, mul_one] using differential_privacy (adjacent (N := N))
    (fun x o => (score query x o : ℝ)) (Real.log t.base) 1
      (Real.log_nonneg t.base_ge_one) (by norm_num) (sensitivity query)

theorem rational_accuracy (t : Tuning) (query : Query Record k) (input : Database N Record)
    (reference : Fin k) (gap : ℝ) :
    (rationalAnswer t query input).toOuterMeasure
      {o | (score query input o : ℝ) ≤ score query input reference - gap} ≤
      (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Real.log t.base * gap)) := by
  rw [rational_exact]
  simpa using accuracy (fun x o => (score query x o : ℝ)) (Real.log t.base)
    (Real.log_nonneg t.base_ge_one) input reference gap
end Dovetail.Privacy.PrivateSelection
