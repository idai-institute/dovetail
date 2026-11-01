import Dovetail.Sampling
import Mathlib.Tactic.Ring

/-! Finite-query concentration for adaptive mining trials. Fresh seeds are
sampled from an explicit finite uniform law; success is computed by the
transition, not sampled as an assumed independent block winner. The failure
probability is the actual fraction of failing seeds in the current state.
The state can include arbitrary adversarial memory and private history. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.AdaptiveMining
open scoped ENNReal BigOperators

variable {S Seed : Type} [Fintype Seed] [Nonempty Seed]

def weighted {X : Type} (p : PMF X) (f : X → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * f x

theorem weighted_pure {X : Type} (x : X) (f : X → ℝ≥0∞) :
    weighted (PMF.pure x) f = f x := by
  classical
  unfold weighted
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [PMF.pure_apply, hy]

theorem weighted_bind {X Y : Type} (p : PMF X) (q : X → PMF Y) (f : Y → ℝ≥0∞) :
    weighted (p.bind q) f = weighted p (fun x => weighted (q x) f) := by
  unfold weighted
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

theorem weighted_map {X Y : Type} (p : PMF X) (g : X → Y) (f : Y → ℝ≥0∞) :
    weighted (p.map g) f = weighted p (fun x => f (g x)) := by
  simp only [PMF.map, weighted_bind, Function.comp_apply, weighted_pure]

theorem weighted_mono {X : Type} (p : PMF X) (f g : X → ℝ≥0∞)
    (h : ∀ x, f x ≤ g x) : weighted p f ≤ weighted p g := by
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _

theorem weighted_scale {X : Type} (p : PMF X) (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    weighted p (fun x => c * f x) = c * weighted p f := by
  unfold weighted
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  ring

def indicator (b : Bool) : ℕ := if b then 1 else 0

def failure (step : S → Seed → S × Bool) (s : S) : ℝ≥0∞ :=
  Sampling.law (fun seed => (step s seed).2) false

theorem failure_fraction (step : S → Seed → S × Bool) (s : S) :
    failure step s =
      (Sampling.count (fun seed => (step s seed).2) false : ℝ≥0∞) / Fintype.card Seed :=
  Sampling.law_apply _ _

theorem failure_eq_zero (step : S → Seed → S × Bool) (s : S)
    (h : ∀ seed, (step s seed).2 = true) : failure step s = 0 := by
  classical
  rw [failure_fraction]
  simp [Sampling.count, h]

/-- One seed is sampled per attempt. Future plans may adapt to the updated
state, including previous samples stored in its memory. -/
def run (step : S → Seed → S × Bool) : ℕ → S → PMF (S × ℕ)
  | 0, s => PMF.pure (s, 0)
  | t + 1, s => (PMF.uniformOfFintype Seed).bind fun seed =>
      let next := step s seed
      (run step t next.1).map fun out => (out.1, indicator next.2 + out.2)

theorem run_invariant (step : S → Seed → S × Bool) (P : S → Prop)
    (preserved : ∀ s, P s → ∀ seed, P (step s seed).1)
    (t : ℕ) (s : S) (hs : P s) :
    ∀ out ∈ (run step t s).support, P out.1 ∧ out.2 ≤ t := by
  induction t generalizing s with
  | zero =>
      intro out h
      have he : out = (s, 0) := by simpa [run] using h
      subst out
      exact ⟨hs, le_rfl⟩
  | succ t ih =>
      intro out h
      obtain ⟨seed, _, hseed⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨tail, htail, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hseed
      have ht := ih _ (preserved s hs seed) tail htail
      refine ⟨ht.1, ?_⟩
      have hb : indicator (step s seed).2 ≤ 1 := by cases (step s seed).2 <;> decide
      omega

theorem run_progress (step : S → Seed → S × Bool) (P : S → Prop) (rank : S → ℕ)
    (unit : ℕ) (preserved : ∀ s, P s → ∀ seed, P (step s seed).1)
    (progress : ∀ s, P s → ∀ seed,
      rank s + unit * indicator (step s seed).2 ≤ rank (step s seed).1)
    (t : ℕ) (s : S) (hs : P s) :
    ∀ out ∈ (run step t s).support, rank s + unit * out.2 ≤ rank out.1 := by
  induction t generalizing s with
  | zero =>
      intro out h
      have he : out = (s, 0) := by simpa [run] using h
      subst out
      simp
  | succ t ih =>
      intro out h
      obtain ⟨seed, _, hseed⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨tail, htail, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hseed
      have ht := ih _ (preserved s hs seed) tail htail
      have hp := progress s hs seed
      simp only [Nat.mul_add]
      omega

/-- This factor is the Bernoulli lower-tail generating-function bound, derived
from a bound on the current finite sample's failure fraction. -/
def factor (δ z : ℝ≥0∞) : ℝ≥0∞ := z + (1 - z) * δ

theorem one_trial_moment (step : S → Seed → S × Bool) (s : S)
    (δ z : ℝ≥0∞) (hz : z ≤ 1) (hf : failure step s ≤ δ) :
    weighted (PMF.uniformOfFintype Seed) (fun seed => z ^ indicator (step s seed).2) ≤
      factor δ z := by
  let p := Sampling.law (fun seed => (step s seed).2)
  have hsum : p false + p true = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe
  have hp : p false ≤ δ := hf
  have he : weighted (PMF.uniformOfFintype Seed)
      (fun seed => z ^ indicator (step s seed).2) = p false + z * p true := by
    rw [← weighted_map (PMF.uniformOfFintype Seed) (fun seed => (step s seed).2)
      (fun b : Bool => z ^ indicator b)]
    change weighted p (fun b => z ^ indicator b) = p false + z * p true
    simp [weighted, tsum_fintype, Fintype.sum_bool, indicator, mul_comm, add_comm]
  rw [he]
  calc
    p false + z * p true = ((1 - z) + z) * p false + z * p true := by
      rw [tsub_add_cancel_of_le hz, one_mul]
    _ = (1 - z) * p false + z * (p false + p true) := by ring
    _ = z + (1 - z) * p false := by rw [hsum, mul_one, add_comm]
    _ ≤ factor δ z := add_le_add_right (mul_le_mul_right hp _) _

/-- A finite-horizon premise on local query outcomes at every reachable state.
It does not require a positive success rate after the requested horizon. -/
def FailureBound (step : S → Seed → S × Bool) (δ : ℝ≥0∞) : ℕ → S → Prop
  | 0, _ => True
  | t + 1, s => failure step s ≤ δ ∧ ∀ seed, FailureBound step δ t (step s seed).1

/-- Independence is needed only for the fresh seeds. Outcomes can be correlated
through arbitrary adaptive state, provided the local failure bound holds. -/
theorem run_moment (step : S → Seed → S × Bool)
    (δ z : ℝ≥0∞) (hz : z ≤ 1)
    (t : ℕ) (s : S) (bound : FailureBound step δ t s) :
    weighted (run step t s) (fun out => z ^ out.2) ≤ factor δ z ^ t := by
  induction t generalizing s with
  | zero => simp [run, weighted_pure]
  | succ t ih =>
      calc
        weighted (run step (t + 1) s) (fun out => z ^ out.2) =
            weighted (PMF.uniformOfFintype Seed) (fun seed =>
              z ^ indicator (step s seed).2 *
                weighted (run step t (step s seed).1) (fun out => z ^ out.2)) := by
          simp only [run, weighted_bind, weighted_map, pow_add, weighted_scale]
        _ ≤ weighted (PMF.uniformOfFintype Seed) (fun seed =>
              z ^ indicator (step s seed).2 * factor δ z ^ t) :=
          weighted_mono _ _ _ fun seed => mul_le_mul_right (ih _ (bound.2 seed)) _
        _ = factor δ z ^ t * weighted (PMF.uniformOfFintype Seed)
              (fun seed => z ^ indicator (step s seed).2) := by
          simp only [mul_comm (z ^ _) (factor δ z ^ t), weighted_scale]
        _ ≤ factor δ z ^ t * factor δ z :=
          mul_le_mul_right (one_trial_moment step s δ z hz bound.1) _
        _ = factor δ z ^ (t + 1) := (pow_succ _ _).symm

theorem count_lower_tail_weighted (step : S → Seed → S × Bool)
    (δ z : ℝ≥0∞) (hz : z ≤ 1)
    (t k : ℕ) (s : S) (bound : FailureBound step δ t s) :
    z ^ k * (run step t s).toOuterMeasure {out | out.2 ≤ k} ≤ factor δ z ^ t := by
  classical
  apply le_trans ?_ (run_moment step δ z hz t s bound)
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro out
  by_cases h : out.2 ≤ k
  · simp only [Set.indicator, Set.mem_setOf_eq, h, if_true]
    rw [mul_comm (z ^ k)]
    exact mul_le_mul_right (pow_le_pow_right_of_le_one' hz h) _
  · simp [Set.indicator, h]

/-- Explicit finite-horizon lower-tail bound for the number of successful
trials. Choosing a positive z below one yields exponential bounds. -/
theorem count_lower_tail (step : S → Seed → S × Bool)
    (δ z : ℝ≥0∞) (hz0 : z ≠ 0) (hz : z ≤ 1)
    (t k : ℕ) (s : S) (bound : FailureBound step δ t s) :
    (run step t s).toOuterMeasure {out | out.2 ≤ k} ≤ factor δ z ^ t / z ^ k := by
  have hzt : z ≠ ⊤ := ne_top_of_le_ne_top (by simp) hz
  apply (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hz0))
    (Or.inl (ENNReal.pow_ne_top hzt))).mpr
  simpa only [mul_comm] using count_lower_tail_weighted step δ z hz t k s bound

/-- Transfer the count bound to a progress observable whose increment was
proved from the transition, rather than assumed as a probability inequality. -/
theorem progress_lower_tail (step : S → Seed → S × Bool) (P : S → Prop) (rank : S → ℕ)
    (unit : ℕ) (preserved : ∀ s, P s → ∀ seed, P (step s seed).1)
    (progress : ∀ s, P s → ∀ seed,
      rank s + unit * indicator (step s seed).2 ≤ rank (step s seed).1)
    (δ z : ℝ≥0∞) (hz0 : z ≠ 0) (hz : z ≤ 1)
    (t k : ℕ) (s : S) (hs : P s) (bound : FailureBound step δ t s) :
    (run step t s).toOuterMeasure {out | rank out.1 < rank s + unit * k} ≤
      factor δ z ^ t / z ^ k := by
  apply le_trans ?_ (count_lower_tail step δ z hz0 hz t k s bound)
  apply PMF.toOuterMeasure_mono
  intro out h
  have hg := run_progress step P rank unit preserved progress t s hs out h.2
  change out.2 ≤ k
  by_contra hn
  have hm := Nat.mul_le_mul_left unit (show k ≤ out.2 by omega)
  have hbad : rank out.1 < rank s + unit * k := h.1
  omega

end Dovetail.Consensus.Bitcoin.AdaptiveMining
