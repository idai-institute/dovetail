import Dovetail.Properties.Privacy
import Mathlib.Probability.Distributions.Uniform

noncomputable section
namespace Dovetail.Sampling
open scoped ENNReal BigOperators
variable {Seed Output : Type} [Fintype Seed] [Nonempty Seed] [DecidableEq Output]

def law (sampler : Seed → Output) : PMF Output := (PMF.uniformOfFintype Seed).map sampler

def count (sampler : Seed → Output) (y : Output) : ℕ :=
  (Finset.univ.filter (fun s => y = sampler s)).card

/-- A finite sampler certificate is converted into a theorem about a normalized PMF. -/
theorem law_apply (sampler : Seed → Output) (y : Output) :
    law sampler y = (count sampler y : ℝ≥0∞) / Fintype.card Seed := by
  classical
  simp only [law, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter]
  simp [count, div_eq_mul_inv]

theorem laws_equal (f g : Seed → Output) (h : ∀ y, count f y = count g y) : law f = law g := by
  ext y
  rw [law_apply, law_apply, h y]

theorem likelihood_of_counts (f g : Seed → Output) (factor : ℕ) (y : Output)
    (h : count f y ≤ factor * count g y) :
    law f y ≤ (factor : ℝ≥0∞) * law g y := by
  have hc : (count f y : ℝ≥0∞) ≤ (factor : ℝ≥0∞) * count g y := by exact_mod_cast h
  simp only [law_apply, div_eq_mul_inv]
  simpa only [mul_assoc] using mul_le_mul_right' hc ((Fintype.card Seed : ℝ≥0∞)⁻¹)

/-- Pointwise likelihood bounds imply bounds for every event, not just atoms. -/
theorem event_bound {p q : PMF Output} {factor : ℝ≥0∞}
    (h : ∀ y, p y ≤ factor * q y) (B : Set Output) :
    p.toOuterMeasure B ≤ factor * q.toOuterMeasure B := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hy : y ∈ B <;> simp [hy, h y]
end Dovetail.Sampling
