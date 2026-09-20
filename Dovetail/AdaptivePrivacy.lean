import Dovetail.ApproximatePrivacy
import Dovetail.Sampling

noncomputable section
namespace Dovetail.Properties
open scoped ENNReal

/-- The next release may depend on the entire previously released transcript.
    Pointwise likelihood ratios compose through the actual adaptive bind law. -/
theorem adaptive_likelihood {X Y : Type} (p q : PMF X) (left right : X → PMF Y)
    (a b : ℝ≥0∞) (first : ∀ x, p x ≤ a * q x)
    (second : ∀ x y, left x y ≤ b * right x y) :
    ∀ y, (p.bind left) y ≤ (a * b) * (q.bind right) y := by
  intro y
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  calc
    p x * left x y ≤ (a * q x) * (b * right x y) := mul_le_mul' (first x) (second x y)
    _ = a * b * (q x * right x y) := by ac_rfl

/-- Pure differential privacy composes adaptively, with additive epsilon.
    The second mechanism is checked for every public transcript, including transcripts
    that have zero probability for one input. -/
theorem differential_adaptive {Input X Y : Type} [Nonempty X] (adjacent : Input → Input → Prop)
    (first : Input → PMF X) (second : Input → X → PMF Y)
    (epsilon₁ epsilon₂ : ℝ)
    (h₁ : DifferentialPrivacy epsilon₁ 0 adjacent first)
    (h₂ : ∀ x, DifferentialPrivacy epsilon₂ 0 adjacent (fun input => second input x)) :
    DifferentialPrivacy (epsilon₁ + epsilon₂) 0 adjacent
      (fun input => (first input).bind (second input)) := by
  classical
  refine ⟨add_nonneg h₁.1 ?_, ?_⟩
  · exact (h₂ (Classical.choice inferInstance)).1
  · intro input input' near event
    have atom₁ : ∀ x, first input x ≤ ENNReal.ofReal (Real.exp epsilon₁) * first input' x := by
      intro x
      simpa [PMF.toOuterMeasure_apply_singleton] using h₁.2 input input' near {x}
    have atom₂ : ∀ x y, second input x y ≤ ENNReal.ofReal (Real.exp epsilon₂) * second input' x y := by
      intro x y
      simpa [PMF.toOuterMeasure_apply_singleton] using (h₂ x).2 input input' near {y}
    have bound := Sampling.event_bound (adaptive_likelihood _ _ _ _ _ _ atom₁ atom₂) event
    simpa [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)] using bound

/-- Data-independent postprocessing preserves the complete event-based guarantee. -/
theorem differential_postprocess {Input Output View : Type}
    (adjacent : Input → Input → Prop) (law : Input → PMF Output) (view : Output → View)
    (epsilon : ℝ) (delta : ℝ≥0∞) (privacy : DifferentialPrivacy epsilon delta adjacent law) :
    DifferentialPrivacy epsilon delta adjacent (fun input => (law input).map view) := by
  refine ⟨privacy.1, ?_⟩
  intro input input' near event
  simp only [PMF.toOuterMeasure_map_apply]
  exact privacy.2 input input' near (view ⁻¹' event)

/-- Adaptive composition protects the *whole released transcript*, retaining the
    first release as well as the reply chosen from it. Repeating this construction
    gives a finite adaptive transcript, not merely its last marginal. -/
theorem differential_adaptive_transcript {Input X Y : Type} [Nonempty X]
    (adjacent : Input → Input → Prop) (first : Input → PMF X) (second : Input → X → PMF Y)
    (epsilon₁ epsilon₂ : ℝ)
    (h₁ : DifferentialPrivacy epsilon₁ 0 adjacent first)
    (h₂ : ∀ x, DifferentialPrivacy epsilon₂ 0 adjacent (fun input => second input x)) :
    DifferentialPrivacy (epsilon₁ + epsilon₂) 0 adjacent
      (fun input => (first input).bind (fun x => (second input x).map (fun y => (x, y)))) :=
  differential_adaptive adjacent first _ epsilon₁ epsilon₂ h₁ (fun x =>
    differential_postprocess adjacent (fun input => second input x) (fun y => (x, y)) epsilon₂ 0 (h₂ x))

/-- Distributional implementation error transfers a DP guarantee to the actual
    mechanism. Error on the right input is multiplied by exp(epsilon); hiding that
    factor would be unsound. Failure-event couplings can supply both errors. -/
theorem differential_of_approximation {Input Output : Type}
    (adjacent : Input → Input → Prop) (actual ideal : Input → PMF Output)
    (epsilon : ℝ) (delta error : ℝ≥0∞)
    (privacy : DifferentialPrivacy epsilon delta adjacent ideal)
    (close : ∀ input, StatisticalDistanceAtMost error (actual input) (ideal input)) :
    DifferentialPrivacy epsilon (delta + error + ENNReal.ofReal (Real.exp epsilon) * error) adjacent actual := by
  refine ⟨privacy.1, ?_⟩
  intro input input' near event
  calc
    (actual input).toOuterMeasure event ≤ (ideal input).toOuterMeasure event + error := (close input event).1
    _ ≤ (ENNReal.ofReal (Real.exp epsilon) * (ideal input').toOuterMeasure event + delta) + error :=
      add_le_add_right (privacy.2 input input' near event) _
    _ ≤ (ENNReal.ofReal (Real.exp epsilon) * ((actual input').toOuterMeasure event + error) + delta) + error :=
      add_le_add_right (add_le_add_right (mul_le_mul_left' (close input' event).2 _) _) _
    _ = _ := by rw [mul_add]; ac_rfl
end Dovetail.Properties
