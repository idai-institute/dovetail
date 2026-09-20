import Dovetail.Core
import Dovetail.Temporal
import Dovetail.Probability
import Dovetail.Properties.Privacy

noncomputable section
namespace Dovetail

/-- The prior, scheduler/adversary class and utility interpretation belong to the
    verification context, rather than being inferred from the honest protocol. -/
structure Context {n : ℕ} (A : Arena n) where
  prior : PMF A.Types
  environments : Set A.Environment
  environments_nonempty : environments.Nonempty
  utility : A.Types → (ℕ → A.Hist) → Fin n → ℝ

namespace Arena
variable {n : ℕ} (A : Arena n)

def AgreesOutside (honest σ : A.Profile) (B : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ B → σ i = honest i

/-- All support-compatible infinite paths, including infinite paths of probability
    zero. Thus universal path liveness is stronger than almost-sure liveness. -/
def Executions (θ : A.Types) (σ : A.Profile) (η : A.Environment) : Set (ℕ → A.Hist) :=
  {ρ | Temporal.Execution (fun h => h ∈ (A.run θ σ η 0).support)
    (fun h h' => h' ∈ (A.next θ σ η h).support) ρ}

theorem invariant_all_paths {θ : A.Types} {I : A.State → Prop} (inv : A.Invariant θ I)
    (σ : A.Profile) (η : A.Environment) {ρ : ℕ → A.Hist}
    (hρ : ρ ∈ A.Executions θ σ η) : Temporal.Always (I ∘ History.current) ρ := by
  change Temporal.Execution (fun h => h ∈ (A.run θ σ η 0).support)
    (fun h h' => h' ∈ (A.next θ σ η h).support) ρ at hρ
  apply Temporal.invariant (I := I ∘ History.current)
    (initial := fun h => h ∈ (A.run θ σ η 0).support)
    (step := fun h h' => h' ∈ (A.next θ σ η h).support) _ _ hρ
  · intro h hh
    exact A.run_invariant inv σ η 0 h hh
  · intro h h' hi hh'
    exact A.next_preserves inv σ η hi hh'

/-- Trace contracts against at most k Byzantine controllers. Fully correlated,
    pooled-information faults can instead use `nextCoalition` in the execution law. -/
def ByzantineCorrect (honest : A.Profile) (environments : Set A.Environment)
    (k : ℕ) (correct : Finset (Fin n) → (ℕ → A.Hist) → Prop) : Prop :=
  environments.Nonempty ∧ ∀ θ B, B.card ≤ k → ∀ σ, A.AgreesOutside honest σ B →
    ∀ η ∈ environments, ∀ ρ ∈ A.Executions θ σ η, correct B ρ

def FiniteConfidentiality {Public : Type} (honest : A.Profile)
    (environments : Set A.Environment) (samePublic : A.Types → A.Types → Prop)
    (observe : A.Hist → Public) : Prop :=
  environments.Nonempty ∧ ∀ η ∈ environments, ∀ t θ θ', samePublic θ θ' →
    (A.run θ honest η t).map observe = (A.run θ' honest η t).map observe

end Arena
end Dovetail
