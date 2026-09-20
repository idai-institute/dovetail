import Dovetail.Temporal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Dovetail.Temporal

/-- Fair scheduling can discharge eventual progress even when individual steps
    stutter. A strictly smaller future rank or completion suffices at each state. -/
theorem fair_rank_termination {S : Type} {ρ : Trace S} {rank : S → ℕ} {done : S → Prop}
    (progress : ∀ t, ¬ done (ρ t) → ∃ u ≥ t, done (ρ u) ∨ rank (ρ u) < rank (ρ t)) :
    Eventually done ρ := by
  have aux : ∀ r t, rank (ρ t) = r → ∃ u ≥ t, done (ρ u) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro t hr
      by_cases hd : done (ρ t)
      · exact ⟨t, le_rfl, hd⟩
      · obtain ⟨u, htu, hu⟩ := progress t hd
        rcases hu with hu | hu
        · exact ⟨u, htu, hu⟩
        · obtain ⟨v, huv, hv⟩ := ih (rank (ρ u)) (by omega) u rfl
          exact ⟨v, htu.trans huv, hv⟩
  obtain ⟨u, _, hu⟩ := aux (rank (ρ 0)) 0 rfl
  exact ⟨u, hu⟩

theorem sampled_rank_bound {S : Type} {ρ : Trace S} {rank : S → ℕ} {done : S → Prop}
    (block : ℕ)
    (progress : ∀ n, ¬ done (ρ (block * n)) →
      rank (ρ (block * (n + 1))) < rank (ρ (block * n))) :
    ∃ t ≤ block * rank (ρ 0), done (ρ t) := by
  obtain ⟨n, hn, hd⟩ := rank_termination
    (ρ := fun n => ρ (block * n)) (rank := rank) (done := done) progress
  refine ⟨block * n, ?_, hd⟩
  simpa using Nat.mul_le_mul_left block hn

end Dovetail.Temporal

namespace Dovetail.Probability
open scoped BigOperators

/-- Apply to actual nontermination tail probabilities after proving the conditional
    progress recurrence. No independence assumption is needed for this inequality. -/
theorem geometric_tail (tail : ℕ → ℝ) (p : ℝ) (hp : p ≤ 1)
    (initial : tail 0 ≤ 1)
    (progress : ∀ n, tail (n + 1) ≤ (1 - p) * tail n) :
    ∀ n, tail n ≤ (1 - p) ^ n := by
  intro n
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    calc
      tail (n + 1) ≤ (1 - p) * tail n := progress n
      _ ≤ (1 - p) * (1 - p) ^ n := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - p) ^ (n + 1) := by rw [pow_succ]; ring

/-- A finite tail-sum bound; an expected stopping-time theorem additionally uses
    the tail-sum identity for the actual probability law. -/
theorem geometric_tail_sum (tail : ℕ → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (bound : ∀ n, tail n ≤ (1 - p) ^ n) :
    ∀ n, p * (∑ k ∈ Finset.range n, tail k) ≤ 1 - (1 - p) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have h := mul_le_mul_of_nonneg_left (bound n) hp
    nlinarith

end Dovetail.Probability
