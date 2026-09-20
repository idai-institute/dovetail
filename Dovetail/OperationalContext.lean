import Dovetail.Bayesian
import Dovetail.Controllers

noncomputable section
namespace Dovetail

/-- A finite verification context binds utility, prior, outside options and the
    nonempty scheduler class to the same arena. A selected environment is reused
    for baseline and deviations. -/
structure OperationalContext {n : ℕ} (A : Arena n) where
  prior : PMF A.Types
  environments : Set A.Environment
  environments_nonempty : environments.Nonempty
  horizon : ℕ
  utility : A.Types → A.Hist → Fin n → ℝ
  outside : (i : Fin n) → A.PrivateType i → ℝ
  integrable : ∀ θ σ η, η ∈ environments → ∀ i,
    Summable (fun h => (A.run θ σ η horizon h).toReal * utility θ h i)

namespace OperationalContext
variable {n : ℕ} {A : Arena n} (C : OperationalContext A)

def game (θ : A.Types) (η : A.Environment) (hη : η ∈ C.environments) : StrategicGame (Fin n) :=
  Probability.finiteGame A θ η C.horizon (C.utility θ) (fun σ i => C.integrable θ σ η hη i)

def bayesianGame (η : A.Environment) (hη : η ∈ C.environments) : BayesianGame (Fin n) :=
  Probability.bayesianFiniteGame A η C.horizon C.utility (fun θ σ i => C.integrable θ σ η hη i)

/-- The Bayesian prior is the prior declared by this operational context. -/
def bayesianPrior (η : A.Environment) (hη : η ∈ C.environments) :
    (C.bayesianGame η hη).Prior := ⟨C.prior⟩

/-- Conditional summability is additional to integrability of each individual run.
    It is automatic for finite type spaces, but not for arbitrary countable priors. -/
def bayesianContext (η : A.Environment) (hη : η ∈ C.environments)
    (conditional : ∀ i t (h : (C.bayesianPrior η hη).Supported i t)
      (σ : (C.bayesianGame η hη).Policy),
      Summable (fun θ => (((C.bayesianPrior η hη).posterior i t h) θ).toReal *
        (C.bayesianGame η hη).payoff θ ((C.bayesianGame η hη).atType σ θ) i)) :
    (C.bayesianGame η hη).Context where
  toPrior := C.bayesianPrior η hη
  integrable := conditional

def RobustNash (honest : A.Profile) (ε : ℝ) : Prop :=
  ∀ θ η (hη : η ∈ C.environments), (C.game θ η hη).EpsilonNash ε honest

def ByzantineCorrect (honest : A.Profile) (k : ℕ)
    (correct : Finset (Fin n) → (ℕ → A.Hist) → Prop) : Prop :=
  A.ByzantineCorrect honest C.environments k correct

def StatefulByzantineCorrect (honest : A.Profile) (k : ℕ)
    (active : A.Hist → Bool) (idle : (i : Fin n) → A.Action i)
    (correct : Finset (Fin n) → Trace A.Hist → Prop) : Prop :=
  A.StatefulByzantineCorrect honest C.environments k active idle correct

def ActiveConfidentiality (honest : A.Profile) (coalition : Set (Fin n))
    (samePublic : A.Types → A.Types → Prop) (active : A.Hist → Bool)
    (idle : (i : coalition) → A.Action i.val) : Prop :=
  A.ActiveConfidentiality honest C.environments coalition samePublic active idle
end OperationalContext
end Dovetail
