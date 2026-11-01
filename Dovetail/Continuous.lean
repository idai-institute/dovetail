import Dovetail.KernelArena
import Dovetail.Coupling
import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Continuous finite/infinite execution and regular conditional utility. No atom at
an observed type is required. Conditional guarantees are explicitly almost everywhere;
regular conditional laws have no canonical meaning at individual null types. -/
noncomputable section
namespace Dovetail.MeasureSemantics
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal
variable {S : Type} [MeasurableSpace S]

def stepKernel (next : Kernel S S) (t : ℕ) : Kernel (Finset.Iic t → S) S :=
  next.comap (fun h => h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance (next : Kernel S S) [IsMarkovKernel next] (t : ℕ) :
    IsMarkovKernel (stepKernel next t) := by unfold stepKernel; infer_instance

def pathKernel (next : Kernel S S) [IsMarkovKernel next] : Kernel S (ℕ → S) :=
  (Kernel.traj (X := fun _ => S) (stepKernel next) 0).comap
    (fun s => fun _ : Finset.Iic 0 => s) (Measurable.of_eval (fun _ => measurable_id))

instance (next : Kernel S S) [IsMarkovKernel next] : IsMarkovKernel (pathKernel next) := by
  unfold pathKernel; infer_instance

def infinite (initial : Measure S) (next : Kernel S S) [IsMarkovKernel next] : Measure (ℕ → S) :=
  pathKernel next ∘ₘ initial

instance (initial : Measure S) [IsProbabilityMeasure initial]
    (next : Kernel S S) [IsMarkovKernel next] : IsProbabilityMeasure (infinite initial next) := by
  unfold infinite; infer_instance

/-- Complete finite prefixes are marginals of the same infinite law, for general
    measurable state spaces; this does not require countability of states. -/
theorem infinite_prefix (initial : Measure S) (next : Kernel S S) [IsMarkovKernel next] (t : ℕ) :
    (infinite initial next).map (frestrictLe t) =
      (Kernel.partialTraj (X := fun _ => S) (stepKernel next) 0 t).comap
        (fun s => fun _ : Finset.Iic 0 => s) (Measurable.of_eval (fun _ => measurable_id)) ∘ₘ initial := by
  rw [infinite, Measure.map_comp _ _ (measurable_frestrictLe t)]
  congr 1
  ext s B hB
  rw [Kernel.map_apply _ (measurable_frestrictLe t)]
  simp only [pathKernel, Kernel.comap_apply]
  rw [Kernel.traj_map_frestrictLe_apply]

def Plant.infinite {Action : Type} [MeasurableSpace Action] (P : Plant S Action)
    (policy : Kernel S Action) [IsMarkovKernel policy] : Measure (ℕ → S) :=
  MeasureSemantics.infinite P.initial (P.closed policy)

/-- This game constructor computes every payoff from the same closed infinite
    execution. Initial laws may include prior signals and controller memory. -/
structure InfiniteGame (Player : Type) (S : Type) [MeasurableSpace S] where
  Strategy : Player → Type
  initial : ((i : Player) → Strategy i) → Measure S
  probability : ∀ σ, IsProbabilityMeasure (initial σ)
  next : ((i : Player) → Strategy i) → Kernel S S
  markov : ∀ σ, IsMarkovKernel (next σ)
  utility : (ℕ → S) → Player → ℝ
  integrable : ∀ σ i, Integrable (fun path => utility path i)
    (@infinite S _ (initial σ) (next σ) (markov σ))

namespace InfiniteGame
variable {Player : Type} (G : InfiniteGame Player S)

abbrev toGame : StrategicGame Player where
  Strategy := G.Strategy
  payoff σ i := ∫ path, G.utility path i ∂(@infinite S _ (G.initial σ) (G.next σ) (G.markov σ))
end InfiniteGame

section Conditioning
variable {TypeSpace OwnType : Type} [MeasurableSpace TypeSpace] [StandardBorelSpace TypeSpace]
  [Nonempty TypeSpace] [MeasurableSpace OwnType]

/-- Joint law of observed own type and full hidden type profile. -/
def typeJoint (prior : Measure TypeSpace) (own : TypeSpace → OwnType) : Measure (OwnType × TypeSpace) :=
  prior.map (fun θ => (own θ, θ))

/-- A regular conditional law exists even for continuous, zero-atom private types. -/
def typePosterior (prior : Measure TypeSpace) [IsProbabilityMeasure prior]
    (own : TypeSpace → OwnType) (measurableOwn : Measurable own) : Kernel OwnType TypeSpace := by
  haveI : IsProbabilityMeasure (typeJoint prior own) :=
    (Measure.isProbabilityMeasure_map_iff (measurableOwn.prodMk measurable_id).aemeasurable).mpr
      inferInstance
  exact (typeJoint prior own).condKernel

/-- Disintegration connects posterior and prior; posterior beliefs are not an
    independently supplied utility table. -/
theorem typePosterior_disintegrates (prior : Measure TypeSpace) [IsProbabilityMeasure prior]
    (own : TypeSpace → OwnType) (measurableOwn : Measurable own) :
    (typeJoint prior own).fst ⊗ₘ typePosterior prior own measurableOwn = typeJoint prior own := by
  haveI : IsProbabilityMeasure (typeJoint prior own) :=
    (Measure.isProbabilityMeasure_map_iff (measurableOwn.prodMk measurable_id).aemeasurable).mpr
      inferInstance
  change (typeJoint prior own).fst ⊗ₘ (typeJoint prior own).condKernel = _
  exact Measure.disintegrate _ _

/-- Conditioning and averaging recover the original integrable utility. -/
theorem interim_averages (prior : Measure TypeSpace) [IsProbabilityMeasure prior]
    (own : TypeSpace → OwnType) (measurableOwn : Measurable own)
    (payoff : OwnType × TypeSpace → ℝ) (integrable : Integrable payoff (typeJoint prior own)) :
    (∫ t, ∫ θ, payoff (t, θ) ∂typePosterior prior own measurableOwn t
      ∂(typeJoint prior own).fst) = ∫ pair, payoff pair ∂typeJoint prior own := by
  haveI : IsProbabilityMeasure (typeJoint prior own) :=
    (Measure.isProbabilityMeasure_map_iff (measurableOwn.prodMk measurable_id).aemeasurable).mpr
      inferInstance
  exact Measure.integral_condKernel integrable
end Conditioning
end Dovetail.MeasureSemantics
