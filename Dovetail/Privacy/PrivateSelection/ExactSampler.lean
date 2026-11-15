import Dovetail.Privacy.PrivateSelection.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin

/-! Exact integer-weight sampling by uniform tickets. This reference sampler is
executable (though potentially large), has no floating-point rounding, and is
proved to realize the exponential mechanism for integer scores and integer bases.
The uniform random source itself remains an explicit ideal primitive.
-/
namespace Dovetail.Privacy.PrivateSelection
open scoped BigOperators ENNReal
variable {k : ℕ}

def tickets (weight : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).flatMap (fun o => List.replicate (weight o) o)

theorem tickets_length (weight : Fin k → ℕ) : (tickets weight).length = ∑ o, weight o := by
  simp [tickets, List.length_flatMap, List.finRange, List.map_ofFn, List.sum_ofFn]

theorem tickets_count (weight : Fin k → ℕ) (o : Fin k) : (tickets weight).count o = weight o := by
  simp [tickets, List.count_flatMap, List.count_replicate, List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem tickets_positive [NeZero k] (weight : Fin k → ℕ) (positive : ∀ o, 0 < weight o) :
    0 < (tickets weight).length := by
  rw [tickets_length]
  exact Finset.sum_pos (fun o _ => positive o) Finset.univ_nonempty

/-- Public deterministic mapping from a private uniform ticket to its candidate. -/
def draw (weight : Fin k → ℕ) (seed : Fin (tickets weight).length) : Fin k := (tickets weight)[seed]

theorem count_indices {O : Type} [DecidableEq O] (l : List O) (o : O) :
    (∑ i : Fin l.length, if l[i] = o then 1 else 0) = l.count o := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    change (if a = o then 1 else 0) + (∑ i : Fin rest.length, if rest[i] = o then 1 else 0) = (a :: rest).count o
    rw [ih]
    by_cases h : a = o <;> simp [List.count_cons, h, add_comm]

noncomputable def sampled [NeZero k] (weight : Fin k → ℕ) (positive : ∀ o, 0 < weight o) : PMF (Fin k) :=
  letI : NeZero (tickets weight).length := ⟨ne_of_gt (tickets_positive weight positive)⟩
  Sampling.law (draw weight)

theorem sampled_apply [NeZero k] (weight : Fin k → ℕ) (positive : ∀ o, 0 < weight o) (o : Fin k) :
    sampled weight positive o = (weight o : ℝ≥0∞) / (∑ j, weight j : ℕ) := by
  letI : NeZero (tickets weight).length := ⟨ne_of_gt (tickets_positive weight positive)⟩
  have count : Sampling.count (draw weight) o = weight o := by
    have h := count_indices (tickets weight) o
    simp only [tickets_count, Finset.sum_boole, Nat.cast_id] at h
    rw [Sampling.count, ← h]
    exact congrArg Finset.card (Finset.filter_congr fun s _ => by simp [draw, eq_comm])
  simp only [sampled, Sampling.law_apply, count, Fintype.card_fin, tickets_length]

noncomputable def integerLaw [NeZero k] (weight : Fin k → ℕ) (positive : ∀ o, 0 < weight o) : PMF (Fin k) :=
  Weighted.law (fun o => (weight o : ℝ)) (fun o => Nat.cast_pos.mpr (positive o))

theorem sampled_exact [NeZero k] (weight : Fin k → ℕ) (positive : ∀ o, 0 < weight o) :
    sampled weight positive = integerLaw weight positive := by
  ext o
  rw [sampled_apply, integerLaw, Weighted.law_apply, ENNReal.ofReal_div_of_pos (Weighted.total_pos (fun o => (weight o : ℝ)) (fun o => Nat.cast_pos.mpr (positive o)))]
  simp [Weighted.total, ← Nat.cast_sum]

/-- Exact agreement with real exponential weights: base^score is an integer,
while epsilon = 2 * log(base) * sensitivity. -/
theorem integer_exponential [NeZero k] {Input : Type} (score : Input → Fin k → ℕ)
    (base : ℕ) (positive : 0 < base) (input : Input) :
    sampled (fun o => base ^ score input o) (fun _ => pow_pos positive _) =
      release (fun x o => (score x o : ℝ)) (Real.log base) input := by
  rw [sampled_exact]
  have same : (fun o => ((base ^ score input o : ℕ) : ℝ)) =
      weights (fun x o => (score x o : ℝ)) (Real.log base) input := by
    funext o
    simp [weights, mul_comm (Real.log _), Real.exp_nat_mul,
      Real.exp_log (show (0 : ℝ) < base by exact_mod_cast positive)]
  unfold integerLaw release
  congr 1

end Dovetail.Privacy.PrivateSelection
