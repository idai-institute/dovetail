import Dovetail.Sampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Dovetail.Examples.RandomizedResponse
open scoped ENNReal BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def sample (secret : Bool) (seed : Fin 4) : Bool := if seed.val < 3 then secret else !secret
def law (secret : Bool) : PMF Bool := Sampling.law (sample secret)

theorem counts (secret output : Bool) :
    Sampling.count (sample secret) output = if secret = output then 3 else 1 := by
  cases secret <;> cases output <;> decide +kernel

theorem atom_bound (secret other output : Bool) : law secret output ≤ 3 * law other output := by
  apply Sampling.likelihood_of_counts (sample secret) (sample other) 3 output
  cases secret <;> cases other <;> cases output <;> decide +kernel

theorem differential_privacy : Properties.DifferentialPrivacy (Real.log 3) 0
    (fun _ _ => True) law := by
  constructor
  · exact Real.log_nonneg (by norm_num)
  · intro s t _ B
    have h := Sampling.event_bound (fun y => atom_bound s t y) B
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using h

def pairSample (secret : Bool) (seed : Fin 4 × Fin 4) : Bool × Bool :=
  (sample secret seed.1, sample secret seed.2)

theorem pair_counts_bound : ∀ (s t : Bool) (y : Bool × Bool),
    Sampling.count (pairSample s) y ≤ 9 * Sampling.count (pairSample t) y := by decide +kernel

theorem pair_atom_bound (s t : Bool) (y : Bool × Bool) :
    Sampling.law (pairSample s) y ≤ 9 * Sampling.law (pairSample t) y := by
  exact Sampling.likelihood_of_counts (pairSample s) (pairSample t) 9 y
    (pair_counts_bound s t y)

theorem two_release_privacy : Properties.DifferentialPrivacy (Real.log 9) 0
    (fun _ _ => True) (fun s => Sampling.law (pairSample s)) := by
  constructor
  · exact Real.log_nonneg (by norm_num)
  · intro s t _ B
    have h := Sampling.event_bound (fun y => pair_atom_bound s t y) B
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 9)] using h

theorem original_budget_fails :
    Sampling.count (pairSample true) (true, true) >
      3 * Sampling.count (pairSample false) (true, true) := by decide +kernel

def tripleSample (secret : Bool) (seed : Fin 4 × Fin 4 × Fin 4) : Bool × Bool × Bool :=
  (sample secret seed.1, sample secret seed.2.1, sample secret seed.2.2)

theorem triple_counts_bound : ∀ (s t : Bool) (y : Bool × Bool × Bool),
    Sampling.count (tripleSample s) y ≤ 27 * Sampling.count (tripleSample t) y := by decide +kernel

theorem three_release_privacy : Properties.DifferentialPrivacy (Real.log 27) 0
    (fun _ _ => True) (fun s => Sampling.law (tripleSample s)) := by
  constructor
  · exact Real.log_nonneg (by norm_num)
  · intro s t _ B
    have h := Sampling.event_bound
      (fun y => Sampling.likelihood_of_counts (tripleSample s) (tripleSample t) 27 y
        (triple_counts_bound s t y)) B
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 27)] using h
end Dovetail.Examples.RandomizedResponse
