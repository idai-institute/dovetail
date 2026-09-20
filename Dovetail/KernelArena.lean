import Dovetail.Probability
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Dovetail.MeasureSemantics
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Measurable stochastic dynamics. The state may include the complete history.
    Policies are kernels: continuous actions and priors need not have atoms. -/
structure Plant (S A : Type) [MeasurableSpace S] [MeasurableSpace A] where
  initial : Measure S
  initial_probability : IsProbabilityMeasure initial
  transition : Kernel (S × A) S
  transition_markov : IsMarkovKernel transition

attribute [instance] Plant.initial_probability Plant.transition_markov

variable {S A : Type} [MeasurableSpace S] [MeasurableSpace A]

def Plant.closed (P : Plant S A) (policy : Kernel S A) : Kernel S S :=
  P.transition ∘ₖ (Kernel.id ×ₖ policy)
instance (P : Plant S A) (policy : Kernel S A) [IsMarkovKernel policy] :
    IsMarkovKernel (P.closed policy) := by unfold Plant.closed; infer_instance

def Plant.run (P : Plant S A) (policy : Kernel S A) : ℕ → Measure S
  | 0 => P.initial
  | t + 1 => P.closed policy ∘ₘ P.run policy t

instance (P : Plant S A) (policy : Kernel S A) [IsMarkovKernel policy] (t : ℕ) :
    IsProbabilityMeasure (P.run policy t) := by
  induction t with
  | zero => exact P.initial_probability
  | succ t ih => change IsProbabilityMeasure (P.closed policy ∘ₘ P.run policy t); infer_instance

/-- A local controller only receives its declared observation. Correlated joint
    policies require an explicit common source of information/randomness. -/
def localPolicy {V : Type} [MeasurableSpace V] (controller : Kernel V A)
    (observe : S → V) (hm : Measurable observe) : Kernel S A := controller.comap observe hm

theorem localPolicy_information {V : Type} [MeasurableSpace V] (controller : Kernel V A)
    (observe : S → V) (hm : Measurable observe) {s t : S} (h : observe s = observe t) :
    localPolicy controller observe hm s = localPolicy controller observe hm t := by
  simp [localPolicy, Kernel.comap_apply, h]

section Discrete
variable {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

def discreteKernel (next : X → PMF Y) : Kernel X Y where
  toFun x := (next x).toMeasure
  measurable' := measurable_of_countable _
instance (next : X → PMF Y) : IsMarkovKernel (discreteKernel next) :=
  ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

/-- The measure backend agrees with the original PMF bind; it is not a second,
    unrelated interpretation of discrete transitions. -/
theorem discrete_comp (initial : PMF X) (next : X → PMF Y) :
    discreteKernel next ∘ₘ initial.toMeasure = (initial.bind next).toMeasure := by
  ext B hB
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hB,
    PMF.toMeasure_bind_apply _ _ _ hB]
  apply tsum_congr
  intro x
  simp [discreteKernel, PMF.toMeasure_apply_singleton]
end Discrete

section Continuous
/-- A genuinely non-atomic prior, not a PMF with real-valued point masses. -/
def unitPrior : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
instance : IsProbabilityMeasure unitPrior := by
  constructor
  simp [unitPrior, Real.volume_Icc]

theorem unitPrior_no_atoms (x : ℝ) : unitPrior {x} = 0 := by
  rw [unitPrior, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (by simp)
end Continuous
end Dovetail.MeasureSemantics
