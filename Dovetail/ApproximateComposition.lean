import Dovetail.AdaptivePrivacy
noncomputable section
namespace Dovetail.Properties
open scoped ENNReal BigOperators Classical
variable {X Y Input : Type} [Fintype X]

theorem excess_mass_bound (p q : PMF X) (factor delta : ℝ≥0∞)
    (events : ∀ event : Set X, p.toOuterMeasure event ≤ factor * q.toOuterMeasure event + delta) :
    ∑ x, (p x - factor * q x) ≤ delta := by
  let bad := Finset.univ.filter (fun x => factor * q x < p x)
  have restrict : (∑ x, (p x - factor * q x)) = ∑ x ∈ bad, (p x - factor * q x) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ outside
    have bound : p x ≤ factor * q x := by simpa [bad, not_lt] using outside
    exact tsub_eq_zero_of_le bound
  have norm : (∑ x, p x) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have small : (∑ x ∈ bad, factor * q x) ≤ 1 := calc
    _ ≤ ∑ x ∈ bad, p x := Finset.sum_le_sum (fun x member => le_of_lt (Finset.mem_filter.mp member).2)
    _ ≤ ∑ x, p x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 1 := norm
  have finite : (∑ x ∈ bad, factor * q x) ≠ ∞ := ne_of_lt (small.trans_lt ENNReal.one_lt_top)
  have cancellation : (∑ x ∈ bad, (p x - factor * q x)) + (∑ x ∈ bad, factor * q x) = ∑ x ∈ bad, p x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x member
    exact tsub_add_cancel_of_le (le_of_lt (Finset.mem_filter.mp member).2)
  rw [restrict]
  apply (ENNReal.add_le_add_iff_right finite).mp
  rw [cancellation]
  have event := events (↑bad : Set X)
  simpa only [PMF.toOuterMeasure_apply_finset, Finset.mul_sum, add_comm] using event

theorem weighted_event_bound (p q : PMF X) (factor delta : ℝ≥0∞)
    (events : ∀ event : Set X, p.toOuterMeasure event ≤ factor * q.toOuterMeasure event + delta)
    (test : X → ℝ≥0∞) (bounded : ∀ x, test x ≤ 1) :
    ∑ x, p x * test x ≤ factor * (∑ x, q x * test x) + delta := by
  have excess := excess_mass_bound p q factor delta events
  calc
    ∑ x, p x * test x = ∑ x, ((p x - factor * q x) + min (p x) (factor * q x)) * test x := by
      simp only [tsub_add_min]
    _ = (∑ x, (p x - factor * q x) * test x) + ∑ x, min (p x) (factor * q x) * test x := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ delta + factor * (∑ x, q x * test x) := by
      apply add_le_add
      · exact (Finset.sum_le_sum (fun x _ => (mul_le_mul_left' (bounded x) _).trans_eq (mul_one _))).trans excess
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        simpa only [mul_assoc] using mul_le_mul_right' (min_le_right (p x) (factor * q x)) (test x)
    _ = _ := add_comm _ _
end Dovetail.Properties
namespace Dovetail.Properties
open scoped ENNReal BigOperators Classical
variable {Input X Y : Type} [Fintype X] [Nonempty X]

/-- Basic approximate-DP composition: epsilon and delta add. The first public
release has a finite type; the adaptive second release may have arbitrary PMF support. -/
theorem differential_adaptive_approximate (adjacent : Input → Input → Prop)
    (first : Input → PMF X) (second : Input → X → PMF Y)
    (epsilon₁ epsilon₂ : ℝ) (delta₁ delta₂ : ℝ≥0∞)
    (h₁ : DifferentialPrivacy epsilon₁ delta₁ adjacent first)
    (h₂ : ∀ x, DifferentialPrivacy epsilon₂ delta₂ adjacent (fun input => second input x)) :
    DifferentialPrivacy (epsilon₁ + epsilon₂) (delta₁ + delta₂) adjacent
      (fun input => (first input).bind (second input)) := by
  refine ⟨add_nonneg h₁.1 (h₂ (Classical.choice inferInstance)).1, ?_⟩
  intro input input' near event
  let a := ENNReal.ofReal (Real.exp epsilon₁)
  let b := ENNReal.ofReal (Real.exp epsilon₂)
  let left := fun x => (second input x).toOuterMeasure event
  let right := fun x => (second input' x).toOuterMeasure event
  let clipped := fun x => min (left x) (b * right x)
  have secondBound : ∀ x, left x ≤ b * right x + delta₂ := fun x => (h₂ x).2 input input' near event
  have clipBound : ∀ x, clipped x ≤ 1 := by
    intro x
    apply (min_le_left _ _).trans
    calc
      left x ≤ (second input x).toOuterMeasure Set.univ := (second input x).toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by simp [PMF.toOuterMeasure_apply]
  have firstBound := weighted_event_bound (first input) (first input') a delta₁
    (h₁.2 input input' near) clipped clipBound
  have excess : ∀ x, left x - b * right x ≤ delta₂ := fun x =>
    tsub_le_iff_right.mpr (by simpa only [add_comm] using secondBound x)
  have norm : (∑ x, first input x) = 1 := by simpa only [tsum_fintype] using (first input).tsum_coe
  have bound : (∑ x, first input x * left x) ≤ (a*b) * (∑ x, first input' x * right x) + (delta₁+delta₂) := calc
    _ = (∑ x, first input x * (left x - b * right x)) + ∑ x, first input x * clipped x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_add]
      simp only [clipped, tsub_add_min]
    _ ≤ delta₂ + (a * (∑ x, first input' x * clipped x) + delta₁) := by
      apply add_le_add _ firstBound
      calc
        _ ≤ ∑ x, first input x * delta₂ := Finset.sum_le_sum (fun x _ => mul_le_mul_left' (excess x) _)
        _ = delta₂ := by rw [← Finset.sum_mul, norm, one_mul]
    _ ≤ delta₂ + ((a*b) * (∑ x, first input' x * right x) + delta₁) := by
      apply add_le_add_left (add_le_add_right _ _) _
      calc
        _ ≤ a * (∑ x, first input' x * (b * right x)) := mul_le_mul_left' (Finset.sum_le_sum
          (fun x _ => mul_le_mul_left' (min_le_right _ _) _)) a
        _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ac_rfl
    _ = _ := by ac_rfl
  simpa only [PMF.toOuterMeasure_bind_apply, tsum_fintype, a, b, left, right,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)] using bound

/-- The retained first release is part of the protected transcript. -/
theorem differential_adaptive_approximate_transcript (adjacent : Input → Input → Prop)
    (first : Input → PMF X) (second : Input → X → PMF Y)
    (epsilon₁ epsilon₂ : ℝ) (delta₁ delta₂ : ℝ≥0∞)
    (h₁ : DifferentialPrivacy epsilon₁ delta₁ adjacent first)
    (h₂ : ∀ x, DifferentialPrivacy epsilon₂ delta₂ adjacent (fun input => second input x)) :
    DifferentialPrivacy (epsilon₁ + epsilon₂) (delta₁ + delta₂) adjacent
      (fun input => (first input).bind (fun x => (second input x).map (fun y => (x,y)))) :=
  differential_adaptive_approximate adjacent first _ epsilon₁ epsilon₂ delta₁ delta₂ h₁
    (fun x => differential_postprocess adjacent (fun input => second input x) (fun y => (x,y)) epsilon₂ delta₂ (h₂ x))
end Dovetail.Properties

namespace Dovetail.Properties
open scoped ENNReal BigOperators
variable {Input X : Type} [Fintype X] [Nonempty X]
def adaptiveTranscript (release : (time : ℕ) → Input → (Fin time → X) → PMF X) :
    (time : ℕ) → Input → PMF (Fin time → X)
  | 0, _ => PMF.pure Fin.elim0
  | time+1, input => (adaptiveTranscript release time input).bind
      (fun history => (release time input history).map (Fin.snoc history))

theorem adaptive_transcript_budget (adjacent : Input → Input → Prop)
    (release : (time : ℕ) → Input → (Fin time → X) → PMF X)
    (epsilon : ℕ → ℝ) (delta : ℕ → ℝ≥0∞)
    (privacy : ∀ time history, DifferentialPrivacy (epsilon time) (delta time) adjacent
      (fun input => release time input history)) (time : ℕ) :
    DifferentialPrivacy (∑ k ∈ Finset.range time, epsilon k) (∑ k ∈ Finset.range time, delta k)
      adjacent (adaptiveTranscript release time) := by
  induction time with
  | zero =>
    constructor
    · simp
    · intro input input' _ event
      simp [adaptiveTranscript]
  | succ time ih =>
    have paired := differential_adaptive_approximate_transcript adjacent
      (adaptiveTranscript release time) (release time)
      (∑ k ∈ Finset.range time, epsilon k) (epsilon time)
      (∑ k ∈ Finset.range time, delta k) (delta time) ih (privacy time)
    have observed := differential_postprocess adjacent _
      (fun pair : (Fin time → X) × X => (Fin.snoc pair.1 pair.2 : Fin (time+1) → X)) _ _ paired
    simpa only [adaptiveTranscript, Finset.sum_range_succ, PMF.map_bind, PMF.map_comp, Function.comp_def] using observed
end Dovetail.Properties

namespace Dovetail.Properties
open scoped ENNReal BigOperators Classical
variable {X : Type} [Fintype X]
theorem event_bound_of_excess (p q : PMF X) (factor delta : ℝ≥0∞)
    (bound : ∑ x, (p x - factor * q x) ≤ delta) :
    ∀ event : Set X, p.toOuterMeasure event ≤ factor * q.toOuterMeasure event + delta := by
  intro event
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
  calc
    ∑ x, event.indicator p x ≤ ∑ x, (factor * event.indicator q x + (p x - factor*q x)) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases member : x ∈ event
      · simp only [Set.indicator_of_mem member]
        simpa only [add_comm] using (le_tsub_add : p x ≤ p x - factor * q x + factor * q x)
      · simp [Set.indicator_of_not_mem member]
    _ = factor * (∑ x, event.indicator q x) + ∑ x, (p x - factor * q x) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add_left bound _

theorem event_bound_iff_excess (p q : PMF X) (factor delta : ℝ≥0∞) :
    (∀ event : Set X, p.toOuterMeasure event ≤ factor * q.toOuterMeasure event + delta) ↔
      (∑ x, (p x - factor * q x) ≤ delta) :=
  ⟨excess_mass_bound p q factor delta, event_bound_of_excess p q factor delta⟩
end Dovetail.Properties
