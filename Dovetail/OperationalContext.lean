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

abbrev game (θ : A.Types) (η : A.Environment) (hη : η ∈ C.environments) : StrategicGame (Fin n) :=
  Probability.finiteGame A θ η C.horizon (C.utility θ) (fun σ i => C.integrable θ σ η hη i)

/-- Individual rationality at every complete type profile, taking expectation
over the actual execution at the declared horizon. The reservation utility is
type-dependent. This is neither prior-interim IR nor a pathwise payoff bound;
equating the benchmark with an available abstention action needs a separate proof. -/
def IndividuallyRational (honest : A.Profile) : Prop :=
  ∀ θ η (hη : η ∈ C.environments) i,
    C.outside i (θ i) ≤ (C.game θ η hη).payoff honest i

abbrev bayesianGame (η : A.Environment) (hη : η ∈ C.environments) : BayesianGame (Fin n) :=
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

/-- Ex-post unilateral incentives on an explicit nonempty type domain, against
    randomized deviations with arbitrary private memory. Attackers can act at
    every round. Integrability is an obligation, not an antecedent that can
    silently exclude a profitable attack. The same environment, horizon and
    utility evaluate honest play and deviation. -/
def MemoryNashOn (honest : A.Profile) (types : Set A.Types)
    (idle : (i : Fin n) → A.Action i) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ types.Nonempty ∧ ∀ θ ∈ types, ∀ η (hη : η ∈ C.environments),
    ∀ (i : Fin n) (Memory : Type) (attack : A.CoalitionPolicy {i} Memory),
    ∃ integrable : Summable (fun w =>
        (A.runCoalition θ honest η attack (fun _ => true) (fun j => idle j.val) C.horizon w).toReal *
          C.utility θ w.1 i),
      A.coalitionPayoff θ honest η attack (fun _ => true) (fun j => idle j.val) C.horizon
        (fun h => C.utility θ h i) integrable ≤ (C.game θ η hη).payoff honest i + ε

def MemoryNash (honest : A.Profile) (idle : (i : Fin n) → A.Action i) (ε : ℝ) : Prop :=
  C.MemoryNashOn honest Set.univ idle ε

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
