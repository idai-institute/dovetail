import Dovetail.InfiniteEvents
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Infinite-law refinement derived from initial and one-step PMF simulations.
Complete finite-prefix equality determines the whole countable-state path law. Event and
integrable-cost transport then follow from the actual measure pushforward. -/
noncomputable section
namespace Dovetail.Probability
open MeasureTheory ProbabilityTheory Preorder

structure MarkovRefinement {C A : Type} (cInit : PMF C) (cNext : C → PMF C)
    (aInit : PMF A) (aNext : A → PMF A) where
  project : C → A
  initial : cInit.map project = aInit
  step : ∀ c, (cNext c).map project = aNext (project c)

section PrefixExt
variable {A : Type} [MeasurableSpace A]

/-- Equality of complete finite prefixes, not just single-time marginals. -/
theorem measure_eq_of_prefixes (μ ν : Measure (ℕ → A)) [IsFiniteMeasure ν]
    (prefixes : ∀ t, μ.map (frestrictLe t) = ν.map (frestrictLe t)) : μ = ν := by
  let family := fun I : Finset ℕ => ν.map (I.restrict (π := fun _ => A))
  haveI : ∀ I, IsFiniteMeasure (family I) := fun _ => inferInstance
  apply IsProjectiveLimit.unique (P := family) ?_ (fun _ => rfl)
  intro I
  have inclusion : I ⊆ Finset.Iic (I.sup id) := by
    intro i hi
    exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
  have h := congrArg (fun law => law.map (Finset.restrict₂ (π := fun _ => A) inclusion))
    (prefixes (I.sup id))
  have hm : Measurable (Finset.restrict₂ (π := fun _ => A) inclusion) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  try dsimp only at h
  rw [Measure.map_map hm (measurable_frestrictLe _),
    Measure.map_map hm (measurable_frestrictLe _)] at h
  exact h
end PrefixExt

namespace MarkovRefinement
variable {C A : Type} [Countable C] [Countable A]
  {cInit : PMF C} {cNext : C → PMF C} {aInit : PMF A} {aNext : A → PMF A}
  (R : MarkovRefinement cInit cNext aInit aNext)
local instance : MeasurableSpace C := ⊤
local instance : MeasurableSpace A := ⊤

def projectPrefix (t : ℕ) (h : Prefix C t) : Prefix A t := fun i => R.project (h i)
def path (ρ : ℕ → C) : ℕ → A := fun i => R.project (ρ i)

theorem measurable_path : Measurable R.path :=
  Measurable.of_eval fun i => (measurable_of_countable R.project).comp (measurable_pi_apply i)

theorem extend (t : ℕ) (h : Prefix C t) (c : C) :
    R.projectPrefix (t + 1) (extendPrefix t h c) = extendPrefix t (R.projectPrefix t h) (R.project c) := by
  funext i
  simp only [projectPrefix, extendPrefix, IicProdIoc_def]
  split <;> simp [MeasurableEquiv.piSingleton]

theorem prefixes (t : ℕ) :
    (prefixLaw cInit cNext t).map (R.projectPrefix t) = prefixLaw aInit aNext t := by
  induction t with
  | zero =>
    have h := congrArg (fun law : PMF A => law.map (fun x => fun _ : Finset.Iic 0 => x)) R.initial
    simp only [prefixLaw, PMF.map_comp, projectPrefix, Function.comp_def] at h ⊢
    exact h
  | succ t ih =>
    simp only [prefixLaw, PMF.map_bind, PMF.map_comp]
    rw [← ih, PMF.bind_map]
    congr 1
    funext h
    change (cNext (lastPrefix t h)).map _ =
      (aNext (R.project (lastPrefix t h))).map _
    rw [← R.step, PMF.map_comp]
    congr 1
    funext c
    exact R.extend t h c

/-- No infinite-execution law is assumed as an extra premise: it is derived from
local transition simulation and uniqueness of the projective limit. -/
theorem infinite : (infiniteLaw cInit cNext).map R.path = infiniteLaw aInit aNext := by
  apply measure_eq_of_prefixes
  intro t
  rw [Measure.map_map (measurable_frestrictLe t) R.measurable_path]
  change (infiniteLaw cInit cNext).map (R.projectPrefix t ∘ frestrictLe t) = _
  rw [← Measure.map_map (measurable_of_countable (R.projectPrefix t)) (measurable_frestrictLe t),
    infinite_prefixLaw, PMF.toMeasure_map _ _ (measurable_of_countable (R.projectPrefix t)),
    R.prefixes, infinite_prefixLaw]

theorem event (E : Set (ℕ → A)) (measurable : MeasurableSet E) :
    infiniteLaw cInit cNext (R.path ⁻¹' E) = infiniteLaw aInit aNext E := by
  rw [← R.infinite, Measure.map_apply R.measurable_path measurable]

theorem almostSure {P : (ℕ → A) → Prop} (h : AlmostSure (infiniteLaw aInit aNext) P) :
    AlmostSure (infiniteLaw cInit cNext) (P ∘ R.path) := by
  refine ⟨h.1.preimage R.measurable_path, ?_⟩
  exact (R.event {p | ¬ P p} h.1.compl).trans h.2

theorem expected {cost : (ℕ → A) → ℝ} (h : Integrable cost (infiniteLaw aInit aNext)) :
    Integrable (cost ∘ R.path) (infiniteLaw cInit cNext) ∧
      (∫ p, cost (R.path p) ∂infiniteLaw cInit cNext) =
        ∫ p, cost p ∂infiniteLaw aInit aNext := by
  rw [← R.infinite] at h ⊢
  exact ⟨h.comp_aemeasurable R.measurable_path.aemeasurable,
    (integral_map R.measurable_path.aemeasurable h.aestronglyMeasurable).symm⟩
end MarkovRefinement
end Dovetail.Probability
