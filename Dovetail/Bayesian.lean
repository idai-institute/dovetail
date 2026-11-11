import Dovetail.Probability
import Dovetail.Utility

noncomputable section
open scoped Classical
namespace Dovetail.BayesianGame
variable {Player : Type} (B : BayesianGame Player)
abbrev Types := (i : Player) → B.PrivateType i

/-- A declared common prior. Conditional utilities are computed from payoff, never
    supplied independently. The supported-type witness excludes null conditioning. -/
structure Prior where
  law : PMF B.Types

variable {B}

def Prior.Supported (P : B.Prior) (i : Player) (t : B.PrivateType i) : Prop :=
  ∃ θ, θ i = t ∧ θ ∈ P.law.support

def Prior.posterior (P : B.Prior) (i : Player) (t : B.PrivateType i)
    (h : P.Supported i t) : PMF B.Types := P.law.filter {θ | θ i = t} h

structure Context (B : BayesianGame Player) extends B.Prior where
  integrable : ∀ i t (h : toPrior.Supported i t) (σ : B.Policy),
    Summable (fun θ => ((toPrior.posterior i t h) θ).toReal * B.payoff θ (B.atType σ θ) i)

def Context.interim (C : B.Context) (i : Player) (t : B.PrivateType i)
    (h : C.toPrior.Supported i t) (σ : B.Policy) : ℝ :=
  Probability.expectation (C.toPrior.posterior i t h)
    (fun θ => B.payoff θ (B.atType σ θ) i) (C.integrable i t h σ)

theorem Context.interim_constant [Fintype B.Types] (C : B.Context)
    (i : Player) (t : B.PrivateType i) (h : C.toPrior.Supported i t)
    (σ : B.Policy) (value : ℝ) (constant : ∀ θ, B.payoff θ (B.atType σ θ) i = value) :
    C.interim i t h σ = value := by
  unfold Context.interim Probability.expectation
  simp_rw [constant]
  rw [tsum_fintype, ← Finset.sum_mul, FiniteUtility.weights_sum, one_mul]

variable (B)

def BayesianIC (C : B.Context) (ε : ℝ) (σ : B.Policy) : Prop :=
  0 ≤ ε ∧ ∀ i t (h : C.toPrior.Supported i t) (τ : B.PrivateType i → B.Strategy i),
    C.interim i t h (Function.update σ i τ) ≤ C.interim i t h σ + ε

def InterimIR (C : B.Context) (outside : (i : Player) → B.PrivateType i → ℝ)
    (ε : ℝ) (σ : B.Policy) : Prop :=
  ∀ i t (h : C.toPrior.Supported i t), outside i t - ε ≤ C.interim i t h σ

theorem bayesian_ic_ir (C : B.Context) (outside : (i : Player) → B.PrivateType i → ℝ)
    (ε : ℝ) (σ : B.Policy) (ic : B.BayesianIC C ε σ)
    (abstain : B.Policy)
    (available : ∀ i t (h : C.toPrior.Supported i t),
      outside i t ≤ C.interim i t h (Function.update σ i (abstain i))) :
    B.InterimIR C outside ε σ := by
  intro i t h
  have hi := ic.2 i t h (abstain i)
  have ha := available i t h
  linarith
end Dovetail.BayesianGame

namespace Dovetail.Probability
/-- Fixed-environment operational Bayesian game. Policies choose observation-based
    controllers from their own type. Utilities are expectations of actual executions. -/
abbrev bayesianFiniteGame {n : ℕ} (A : Arena n) (η : A.Environment) (horizon : ℕ)
    (utility : A.Types → A.Hist → Fin n → ℝ)
    (integrable : ∀ θ σ i,
      Summable (fun h => (A.run θ σ η horizon h).toReal * utility θ h i)) :
    BayesianGame (Fin n) where
  PrivateType := A.PrivateType
  Strategy := A.Strategy
  payoff θ σ i := expectation (A.run θ σ η horizon) (fun h => utility θ h i)
    (integrable θ σ i)
end Dovetail.Probability
