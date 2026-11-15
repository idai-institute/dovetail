import Dovetail.Coupling

noncomputable section
namespace Dovetail.Properties
open MeasureTheory
open scoped ENNReal BigOperators

/-- A joint law may disagree on a set of mass at most delta. This proves the
    event-based statistical-distance contract, rather than just a pointwise bound. -/
theorem statistical_of_joint {X Y View : Type} (joint : PMF (X × Y))
    (left : X → View) (right : Y → View) (delta : ℝ≥0∞)
    (failure : joint.toOuterMeasure {z | left z.1 ≠ right z.2} ≤ delta) :
    StatisticalDistanceAtMost delta (joint.map (left ∘ Prod.fst))
      (joint.map (right ∘ Prod.snd)) := by
  intro event
  simp only [PMF.toOuterMeasure_map_apply]
  have one (f g : X × Y → View)
      (bound : joint.toOuterMeasure {z | f z ≠ g z} ≤ delta) :
      joint.toOuterMeasure (f ⁻¹' event) ≤ joint.toOuterMeasure (g ⁻¹' event) + delta := by
    have subset : f ⁻¹' event ⊆ (g ⁻¹' event) ∪ {z | f z ≠ g z} := by
      intro z hz
      by_cases eq : f z = g z
      · exact Or.inl (by simpa only [Set.mem_preimage, ← eq] using hz)
      · exact Or.inr eq
    exact (measure_mono subset).trans ((measure_union_le _ _).trans (add_le_add_right bound _))
  refine ⟨one _ _ failure, one _ _ ?_⟩
  simpa only [Function.comp_apply, ne_comm] using failure

/-- A finite family of bad events bounds the failure of an entire observation
    prefix. Events may be arbitrarily dependent or chosen adaptively. -/
theorem statistical_of_failure_events {X Y View : Type} (joint : PMF (X × Y))
    (left : X → View) (right : Y → View) (count : ℕ)
    (bad : Fin count → Set (X × Y)) (budget : Fin count → ℝ≥0∞)
    (covered : ∀ z, left z.1 ≠ right z.2 → ∃ k, z ∈ bad k)
    (bounds : ∀ k, joint.toOuterMeasure (bad k) ≤ budget k) :
    StatisticalDistanceAtMost (∑ k, budget k)
      (joint.map (left ∘ Prod.fst)) (joint.map (right ∘ Prod.snd)) := by
  apply statistical_of_joint
  have inclusion : {z | left z.1 ≠ right z.2} ⊆ ⋃ k, bad k := by
    intro z hz
    obtain ⟨k, hk⟩ := covered z hz
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  exact (measure_mono inclusion).trans
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun k _ => bounds k)))

/-- Per-step *conditional* bad-event bounds imply unconditional bad-event bounds
    for the actual joint transition. No independence is assumed. -/
theorem conditional_failure_bound {X Y : Type} (p : PMF X) (next : X → PMF Y)
    (bad : Set Y) (delta : ℝ≥0∞)
    (bound : ∀ x ∈ p.support, (next x).toOuterMeasure bad ≤ delta) :
    (p.bind next).toOuterMeasure bad ≤ delta := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * delta := by
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : p x = 0
      · simp [hx]
      · exact mul_le_mul_right (bound x ((PMF.mem_support_iff p x).mpr hx)) _
    _ = delta := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
end Dovetail.Properties
