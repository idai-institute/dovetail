import Dovetail.ContinuousBridge

/-! Continuous Bayesian utilities are nested integrals of actual infinite runs.
Regular conditional guarantees are almost everywhere in own type. -/
noncomputable section
namespace Dovetail.MeasureSemantics
open MeasureTheory ProbabilityTheory
open scoped Classical

structure BayesianExecution (Player Θ S : Type) [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace S] where
  Own : Player → Type
  ownSpace : ∀ i, MeasurableSpace (Own i)
  own : (i : Player) → Θ → Own i
  measurableOwn : ∀ i, @Measurable Θ (Own i) _ (ownSpace i) (own i)
  Controller : Player → Type
  prior : Measure Θ
  prior_probability : IsProbabilityMeasure prior
  initial : Θ → ((i : Player) → Controller i) → Measure S
  probability : ∀ θ σ, IsProbabilityMeasure (initial θ σ)
  next : Θ → ((i : Player) → Controller i) → Kernel S S
  markov : ∀ θ σ, IsMarkovKernel (next θ σ)
  utility : Θ → (ℕ → S) → Player → ℝ
  run_integrable : ∀ θ (σ : (i : Player) → Own i → Controller i) i, Integrable (fun path => utility θ path i)
    (@infinite S _ (initial θ (fun i => σ i (own i θ))) (next θ (fun i => σ i (own i θ))) (markov θ _))
  prior_integrable : ∀ (σ : (i : Player) → Own i → Controller i) i, letI := ownSpace i; Integrable
    (fun pair => ∫ path, utility pair.2 path i
      ∂(@infinite S _ (initial pair.2 (fun i => σ i (own i pair.2))) (next pair.2 (fun i => σ i (own i pair.2))) (markov pair.2 _)))
    (typeJoint prior (own i))
  outside : (i : Player) → Own i → ℝ
attribute [instance] BayesianExecution.ownSpace BayesianExecution.prior_probability

namespace BayesianExecution
variable {Player Θ S : Type} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace S] (G : BayesianExecution Player Θ S)
abbrev Policy := (i : Player) → G.Own i → G.Controller i

def payoff (θ : Θ) (σ : G.Policy) (i : Player) : ℝ :=
  ∫ path, G.utility θ path i ∂(@infinite S _ (G.initial θ (fun i => σ i (G.own i θ))) (G.next θ (fun i => σ i (G.own i θ))) (G.markov θ _))
def ownLaw (i : Player) : Measure (G.Own i) := (typeJoint G.prior (G.own i)).fst

def interim (σ : G.Policy) (i : Player) (value : G.Own i) : ℝ :=
  ∫ θ, G.payoff θ σ i ∂typePosterior G.prior (G.own i) (G.measurableOwn i) value

/-- Integrability is guaranteed at almost every observed type; null types are not
    silently assigned a economically meaningful default integral. -/
theorem posterior_integrable (σ : G.Policy) (i : Player) :
    ∀ᵐ value ∂G.ownLaw i, Integrable (fun θ => G.payoff θ σ i)
      (typePosterior G.prior (G.own i) (G.measurableOwn i) value) := by
  haveI : IsProbabilityMeasure (typeJoint G.prior (G.own i)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((G.measurableOwn i).prodMk measurable_id).aemeasurable).mpr inferInstance
  exact (G.prior_integrable σ i).condKernel_ae

theorem interim_averages (σ : G.Policy) (i : Player) :
    (∫ value, G.interim σ i value ∂G.ownLaw i) =
      ∫ pair, G.payoff pair.2 σ i ∂typeJoint G.prior (G.own i) :=
  MeasureSemantics.interim_averages G.prior (G.own i) (G.measurableOwn i)
    (fun pair => G.payoff pair.2 σ i) (G.prior_integrable σ i)

def BayesianIC (epsilon : ℝ) (σ : G.Policy) : Prop :=
  0 ≤ epsilon ∧ ∀ i (deviation : G.Own i → G.Controller i),
    ∀ᵐ value ∂G.ownLaw i,
      G.interim (Function.update σ i deviation) i value ≤ G.interim σ i value + epsilon

def InterimIR (σ : G.Policy) : Prop :=
  ∀ i, ∀ᵐ value ∂G.ownLaw i, G.outside i value ≤ G.interim σ i value
end BayesianExecution
end Dovetail.MeasureSemantics
