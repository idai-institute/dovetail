import Dovetail.Refinement.PathLaw

/-! A measurable path correspondence is the extra obligation for probabilistic
stuttering. Support-path fairness alone is not a measure correspondence. This
module supplies event and expected-cost transport, and a proved finite-clock
construction; it does not infer a random stopping-time law from a rank alone. -/
noncomputable section
namespace Dovetail.Probability
open MeasureTheory

structure PathTransport {C A : Type*} [MeasurableSpace C] [MeasurableSpace A]
    (concrete : Measure C) (abstract : Measure A) where
  path : C → A
  measurable : Measurable path
  law : concrete.map path = abstract

namespace PathTransport
variable {C A : Type*} [MeasurableSpace C] [MeasurableSpace A]
  {concrete : Measure C} {abstract : Measure A} (R : PathTransport concrete abstract)

theorem event (E : Set A) (h : MeasurableSet E) : concrete (R.path ⁻¹' E) = abstract E := by
  conv_rhs => rw [← R.law]
  rw [Measure.map_apply R.measurable h]

theorem almostSure {P : A → Prop} (h : AlmostSure abstract P) :
    AlmostSure concrete (P ∘ R.path) :=
  ⟨h.1.preimage R.measurable, (R.event _ h.1.compl).trans h.2⟩

theorem integrable {cost : A → ℝ} (h : Integrable cost abstract) :
    Integrable (cost ∘ R.path) concrete := by
  rw [← R.law] at h
  exact h.comp_aemeasurable R.measurable.aemeasurable

theorem integral {cost : A → ℝ} (h : Integrable cost abstract) :
    (∫ c, cost (R.path c) ∂concrete) = ∫ a, cost a ∂abstract := by
  rw [← R.law] at h
  conv_rhs => rw [← R.law]
  exact (integral_map R.measurable.aemeasurable h.aestronglyMeasurable).symm

/-- Cost refinement must bound the physical cost separately. Infinite-path law
agreement never means that internal work or byte traffic is free. -/
theorem expectedCost [IsProbabilityMeasure concrete]
    {abstractCost : A → ℝ} {concreteCost : C → ℝ} {bound factor overhead : ℝ}
    (abstractBound : ExpectedCostAtMost abstract abstractCost bound)
    (concreteIntegrable : Integrable concreteCost concrete) (factorNonnegative : 0 ≤ factor)
    (costBound : ∀ c, concreteCost c ≤ factor * abstractCost (R.path c) + overhead) :
    ExpectedCostAtMost concrete concreteCost (factor * bound + overhead) := by
  refine ⟨concreteIntegrable, ?_⟩
  have integrable := R.integrable abstractBound.1
  change Integrable (fun c => abstractCost (R.path c)) concrete at integrable
  calc
    (∫ c, concreteCost c ∂concrete) ≤
        ∫ c, factor * abstractCost (R.path c) + overhead ∂concrete :=
      integral_mono concreteIntegrable (integrable.const_mul factor |>.add (integrable_const _)) costBound
    _ = factor * (∫ a, abstractCost a ∂abstract) + overhead := by
      rw [integral_add (integrable.const_mul _) (integrable_const _), integral_const_mul,
        R.integral abstractBound.1]
      simp
    _ ≤ factor * bound + overhead := add_le_add_right (mul_le_mul_of_nonneg_left
      abstractBound.2 factorNonnegative) _
end PathTransport

/-- A time-preserving local Markov simulation constructs a path transport with
no further measure-law assumption. -/
def MarkovRefinement.transport {C A : Type} [Countable C] [Countable A]
    {cInit : PMF C} {cNext : C → PMF C} {aInit : PMF A} {aNext : A → PMF A}
    (R : MarkovRefinement cInit cNext aInit aNext) :
    @PathTransport (ℕ → C) (ℕ → A) (by letI : MeasurableSpace C := ⊤; infer_instance)
      (by letI : MeasurableSpace A := ⊤; infer_instance)
      (infiniteLaw cInit cNext) (infiniteLaw aInit aNext) := by
  letI : MeasurableSpace C := ⊤
  letI : MeasurableSpace A := ⊤
  exact ⟨R.path, R.measurable_path, R.infinite⟩

section Clock
variable {A : Type} [MeasurableSpace A]

def delay (factor : ℕ) (ρ : ℕ → A) : ℕ → A := fun time => ρ (time / factor)
def sampleClock (factor : ℕ) (ρ : ℕ → A) : ℕ → A := fun time => ρ (time * factor)

theorem delay_measurable (factor : ℕ) : Measurable (delay (A := A) factor) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
theorem sampleClock_measurable (factor : ℕ) : Measurable (sampleClock (A := A) factor) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem sample_delay (factor : ℕ) (positive : 0 < factor) :
    sampleClock (A := A) factor ∘ delay factor = id := by
  funext ρ time
  simp [sampleClock, delay, Nat.mul_div_cancel, positive]

/-- Explicit scheduled semantics: advance the source once every `factor` rounds;
all intermediate states repeat. Unlike arbitrary fair scheduling, this law has
bounded deterministic delays and a proved correspondence. -/
def clockedLaw (source : Measure (ℕ → A)) (factor : ℕ) : Measure (ℕ → A) :=
  source.map (delay factor)

def clockTransport (source : Measure (ℕ → A)) (factor : ℕ) (positive : 0 < factor) :
    PathTransport (clockedLaw source factor) source where
  path := sampleClock factor
  measurable := sampleClock_measurable factor
  law := by
    rw [clockedLaw, Measure.map_map (sampleClock_measurable _) (delay_measurable _),
      sample_delay factor positive, Measure.map_id]

/-- Completion at abstract round `t` occurs at physical round `t * factor`.
This is a pathwise relation, in addition to the measure theorem above. -/
theorem clock_completion {P : A → Prop} (factor : ℕ) (positive : 0 < factor)
    (ρ : ℕ → A) (time : ℕ) (h : P (ρ time)) :
    P (delay factor ρ (time * factor)) := by simpa [delay, positive] using h
end Clock
end Dovetail.Probability
