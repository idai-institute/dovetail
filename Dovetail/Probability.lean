import Dovetail.Core
import Dovetail.GameTheory
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Composition.MeasureComp

noncomputable section
namespace Dovetail.Probability
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal BigOperators

/-- A real-valued expectation requires summability; Lean's default value of a
    divergent `tsum` must not accidentally become a player's utility. -/
def expectation {X : Type} (p : PMF X) (u : X → ℝ)
    (_integrable : Summable (fun x => (p x).toReal * u x)) : ℝ :=
  ∑' x, (p x).toReal * u x

abbrev finiteGame {n : ℕ} (A : Arena n) (θ : A.Types) (η : A.Environment)
    (horizon : ℕ) (utility : A.Hist → Fin n → ℝ)
    (integrable : ∀ σ i, Summable (fun h => (A.run θ σ η horizon h).toReal * utility h i)) :
    StrategicGame (Fin n) where
  Strategy := A.Strategy
  payoff σ i := expectation (A.run θ σ η horizon) (fun h => utility h i) (integrable σ i)

/-- Conditioning on a supported private type constructs an actual normalized law. -/
def posterior {n : ℕ} {TypeOf : Fin n → Type} (prior : PMF ((i : Fin n) → TypeOf i))
    (i : Fin n) (t : TypeOf i)
    (supported : ∃ θ, θ i = t ∧ θ ∈ prior.support) : PMF ((j : Fin n) → TypeOf j) :=
  prior.filter {θ | θ i = t} supported

section Infinite
variable {H : Type} [Countable H]
local instance historyMeasurable : MeasurableSpace H := ⊤

/-- Histories contain all needed memory. The next-step kernel therefore uses
    the last history in the finite trajectory prefix. -/
def historyKernel (next : H → PMF H) (t : ℕ) :
    Kernel ((i : Finset.Iic t) → H) H where
  toFun := fun hs => (next (hs ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
  measurable' := measurable_of_countable _

instance historyKernel_markov (next : H → PMF H) (t : ℕ) :
    IsMarkovKernel (historyKernel next t) := ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

/-- The actual infinite-path measure, obtained by Ionescu–Tulcea and averaging
    its conditional path law over the normalized initial distribution. -/
def infiniteLaw (initial : PMF H) (next : H → PMF H) : Measure (ℕ → H) :=
  Kernel.traj (X := fun _ => H) (historyKernel next) 0 ∘ₘ
    (initial.map (fun h => fun _ : Finset.Iic 0 => h)).toMeasure

instance infiniteLaw_probability (initial : PMF H) (next : H → PMF H) :
    IsProbabilityMeasure (infiniteLaw initial next) := by
  unfold infiniteLaw
  infer_instance

/-- Every conditional finite prefix is the iterated kernel from the construction.
    This is the projective consistency theorem supplied by mathlib. -/
theorem conditional_prefix (next : H → PMF H) (h : (i : Finset.Iic 0) → H) (t : ℕ) :
    (Kernel.traj (X := fun _ => H) (historyKernel next) 0 h).map (frestrictLe t) =
      Kernel.partialTraj (X := fun _ => H) (historyKernel next) 0 t h :=
  Kernel.traj_map_frestrictLe_apply (X := fun _ => H) (κ := historyKernel next) 0 t h

end Infinite

def infiniteRun {n : ℕ} (A : Arena n) [Countable A.Hist]
    (θ : A.Types) (σ : A.Profile) (η : A.Environment) :=
  infiniteLaw (A.run θ σ η 0) (A.next θ σ η)

/-- Measure-level probability and expected-cost properties include measurability
    or integrability obligations, rather than assigning semantics to arbitrary predicates. -/
def AlmostSure {X : Type*} [MeasurableSpace X] (μ : Measure X) (P : X → Prop) : Prop :=
  MeasurableSet {x | P x} ∧ μ {x | ¬ P x} = 0
def ProbabilityAtLeast {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : X → Prop) (p : ℝ≥0∞) : Prop :=
  MeasurableSet {x | P x} ∧ p ≤ μ {x | P x}
def ExpectedCostAtMost {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (cost : X → ℝ) (bound : ℝ) : Prop :=
  Integrable cost μ ∧ (∫ x, cost x ∂μ) ≤ bound

/-- Rational utility on an infinite execution, with an explicit integrability proof. -/
structure IntegrableUtility {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  value : X → ℝ
  integrable : Integrable value μ
def IntegrableUtility.expected {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : IntegrableUtility μ) : ℝ := ∫ x, u.value x ∂μ

end Dovetail.Probability
