import Dovetail.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
namespace Dovetail.Probability
open MeasureTheory
open scoped ENNReal BigOperators
variable {X : Type} [MeasurableSpace X]

/-- Still waiting after step n: the target has not occurred at any earlier time. -/
def survival (done : ℕ → X → Prop) (n : ℕ) : Set X := {x | ∀ k ≤ n, ¬ done k x}

/-- Extended elapsed time, including infinity on runs that never finish. Each
    surviving prefix contributes one step; this counts the first completion time. -/
def waitingTime (done : ℕ → X → Prop) (x : X) : ℝ≥0∞ :=
  ∑' n, (survival done n).indicator (fun _ => (1 : ℝ≥0∞)) x

omit [MeasurableSpace X] in
theorem waitingTime_never (done : ℕ → X → Prop) (x : X) (never : ∀ n, ¬ done n x) :
    waitingTime done x = ∞ := by
  have h : ∀ n, x ∈ survival done n := fun _ k _ => never k
  simp only [waitingTime, Set.indicator_of_mem, h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

omit [MeasurableSpace X] in
theorem waitingTime_first (done : ℕ → X → Prop) (x : X) (t : ℕ)
    (finished : done t x) (first : ∀ k < t, ¬ done k x) : waitingTime done x = t := by
  classical
  have hs : ∀ n, x ∈ survival done n ↔ n < t := by
    intro n
    constructor
    · intro h; by_contra hn; exact h t (by omega) finished
    · intro hn k hk; exact first k (by omega)
  unfold waitingTime
  rw [tsum_eq_sum (s := Finset.range t)]
  · have hr : {n ∈ Finset.range t | n < t} = Finset.range t := by
      ext n; simp
    simpa [Set.indicator, hs] using congrArg (fun s : Finset ℕ => (s.card : ℝ≥0∞)) hr
  · intro n hn
    have : ¬ n < t := by simpa using hn
    simp [Set.indicator, hs, this]

theorem expected_waitingTime (μ : Measure X) (done : ℕ → X → Prop)
    (measurable : ∀ n, MeasurableSet (survival done n)) :
    (∫⁻ x, waitingTime done x ∂μ) = ∑' n, μ (survival done n) := by
  change (∫⁻ x, ∑' n, (survival done n).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) = _
  rw [lintegral_tsum (fun n => (measurable_const.indicator (measurable n)).aemeasurable)]
  simp [lintegral_indicator, measurable]

/-- Integrated drift gives a bound on the actual first-completion time. The
    recurrence is what follows by integrating a conditional drift certificate;
    no independence or fairness assumption is inserted by this theorem. -/
theorem expected_drift_completion (μ : Measure X) (done : ℕ → X → Prop)
    (measurable : ∀ n, MeasurableSet (survival done n))
    (potential : ℕ → ℝ≥0∞) (d : ℝ≥0∞) (positive : d ≠ 0) (finite : d ≠ ∞)
    (initial_finite : potential 0 ≠ ∞)
    (drift : ∀ n, d * μ (survival done n) + potential (n + 1) ≤ potential n) :
    (∫⁻ x, waitingTime done x ∂μ) ≤ potential 0 / d ∧
    μ {x | ∀ n, ¬ done n x} = 0 := by
  have telescope : ∀ n, d * (∑ k ∈ Finset.range n, μ (survival done k)) + potential n ≤ potential 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      exact (add_le_add_right (drift n) _).trans ih
  have bound : (∫⁻ x, waitingTime done x ∂μ) ≤ potential 0 / d := by
    rw [expected_waitingTime μ done measurable]
    apply ENNReal.tsum_le_of_sum_range_le
    intro n
    apply (ENNReal.le_div_iff_mul_le (Or.inl positive) (Or.inl finite)).mpr
    rw [mul_comm]
    exact (le_add_right le_rfl).trans (telescope n)
  refine ⟨bound, ?_⟩
  have hm : Measurable (waitingTime done) :=
    Measurable.ennreal_tsum (fun n => measurable_const.indicator (measurable n))
  have hfin : (∫⁻ x, waitingTime done x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (ne_of_lt (ENNReal.div_lt_top initial_finite positive)) bound
  apply measure_mono_null (fun x hx => waitingTime_never done x hx)
  exact measure_eq_top_of_lintegral_ne_top hm.aemeasurable hfin
end Dovetail.Probability
