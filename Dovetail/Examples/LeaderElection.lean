import Dovetail.Sampling
import Dovetail.Progress
import Dovetail.InfiniteBridge

noncomputable section
namespace Dovetail.Examples.LeaderElection
open scoped ENNReal BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Coins := Fin 4 → Bool

def heads (coins : Coins) : List (Fin 4) := (List.finRange 4).filter coins
def elect (coins : Coins) : Option (Fin 4) := match heads coins with
  | [i] => some i
  | _ => none

theorem weights : Sampling.count elect none = 12 ∧
    ∀ i, Sampling.count elect (some i) = 1 := by decide +kernel

theorem fail_probability : Sampling.law elect none = (3 : ℝ≥0∞) / 4 := by
  rw [Sampling.law_apply, weights.1]
  norm_num [Fintype.card_fun]
  apply (ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)).2
  norm_num

/-- Geometric recursion for repeated fresh rounds. The PMF is constructed by
    sampling the actual four coins in every unsuccessful round. -/
def next : Option (Fin 4) → PMF (Option (Fin 4))
  | none => Sampling.law elect
  | some i => PMF.pure (some i)
def rounds : ℕ → PMF (Option (Fin 4))
  | 0 => PMF.pure none
  | t + 1 => (rounds t).bind next

theorem failure_recurrence (t : ℕ) :
    rounds (t + 1) none = (3 : ℝ≥0∞) / 4 * rounds t none := by
  rw [rounds, PMF.bind_apply, tsum_fintype]
  simp [next, Fintype.sum_option, PMF.pure_apply, fail_probability, mul_comm]

theorem failure_after (t : ℕ) : rounds t none = ((3 : ℝ≥0∞) / 4) ^ t := by
  induction t with
  | zero => simp [rounds]
  | succ t ih => rw [failure_recurrence, ih, pow_succ]; exact mul_comm _ _

theorem nonterminating_support_path : ∀ t, none ∈ (rounds t).support := by
  intro t
  rw [PMF.mem_support_iff, failure_after]
  exact pow_ne_zero _ (by simp)

local instance : MeasurableSpace (Option (Fin 4)) := ⊤

theorem finite_rounds (t : ℕ) : Probability.finiteLaw (PMF.pure none) next t = rounds t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Probability.finiteLaw, ih, rounds]

theorem almost_sure_termination :
    Probability.infiniteLaw (PMF.pure none) next {path | ∀ t, path t = none} = 0 := by
  apply Probability.perpetual_failure_zero (PMF.pure none) next {none}
    (measurableSet_singleton _) ((3 : ℝ≥0∞) / 4) ?_ ?_
  · apply (ENNReal.div_lt_iff (by norm_num) (by simp)).2
    norm_num
  · intro t
    rw [finite_rounds, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), failure_after]

end Dovetail.Examples.LeaderElection
