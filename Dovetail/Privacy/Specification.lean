import Dovetail.ThreatContext
import Dovetail.Properties.Privacy

/-! Reviewed privacy promises. These records make public release, secret variation,
neighboring data and complete runtime observations explicit. Witnesses rule out
advertising a promise with no protected alternatives. They do not replace review
of whether the chosen interface and domain describe the application. -/
noncomputable section
namespace Dovetail.Privacy
open Verification
open scoped ENNReal

structure ReleasePolicy {n : ℕ} {M : Model n} (T : ThreatContext M) where
  Public : ℕ → Type
  release : (time : ℕ) → M.arena.Types → Public time
  Secret : Type
  secret : M.arena.Types → Secret
  protects : Finset (Fin n) → ℕ → Prop
  advertised : ∃ C time, protects C time
  scope : ∀ C time, protects C time → C ∈ T.coalitions ∧ time ≤ M.context.horizon
  alternatives : ∀ C time, protects C time →
    ∃ θ ∈ T.types, ∃ θ' ∈ T.types,
      release time θ = release time θ' ∧ (∀ i ∈ C, θ i = θ' i) ∧ secret θ ≠ secret θ'

namespace ReleasePolicy
variable {n : ℕ} {M : Model n} {T : ThreatContext M} (R : ReleasePolicy T)

/-- Every advertised scope compares the entire observation history and private
attacker memory. There is no candidate-supplied observation projection. -/
def Confidential : Prop :=
  ∀ C time, R.protects C time → ∀ (Memory : Type)
    (attack : M.arena.CoalitionPolicy (↑C : Set (Fin n)) Memory),
    ∀ η ∈ M.context.environments, ∀ θ ∈ T.types, ∀ θ' ∈ T.types,
      R.release time θ = R.release time θ' → (∀ i ∈ C, θ i = θ' i) →
      (T.run C attack θ η time).map (T.observation C θ) =
        (T.run C attack θ' η time).map (T.observation C θ')

theorem of_bounded_confidentiality
    (h : T.BoundedConfidentiality (fun time θ θ' => R.release time θ = R.release time θ')) :
    R.Confidential := by
  intro C time scope Memory attack η hη θ hθ θ' hθ' release own
  exact h C (R.scope C time scope).1 Memory attack η hη time (R.scope C time scope).2
    θ hθ θ' hθ' release own

theorem meaningful : ∃ C time θ θ', R.protects C time ∧ θ ∈ T.types ∧ θ' ∈ T.types ∧
    R.release time θ = R.release time θ' ∧ (∀ i ∈ C, θ i = θ' i) ∧ R.secret θ ≠ R.secret θ' := by
  obtain ⟨C, time, scope⟩ := R.advertised
  obtain ⟨θ, hθ, θ', hθ', release, own, different⟩ := R.alternatives C time scope
  exact ⟨C, time, θ, θ', scope, hθ, hθ', release, own, different⟩
end ReleasePolicy

structure Adjacency (Input : Type) where
  domain : Set Input
  neighbors : Input → Input → Prop
  symmetric : Symmetric neighbors
  in_domain : ∀ {x y}, neighbors x y → x ∈ domain ∧ y ∈ domain
  meaningful : ∃ x y, neighbors x y ∧ x ≠ y

namespace Adjacency
variable {Input Output : Type} (A : Adjacency Input)

def DifferentialPrivacy (ε : ℝ) (δ : ℝ≥0∞) (law : Input → PMF Output) : Prop :=
  Properties.DifferentialPrivacy ε δ A.neighbors law

theorem both_directions {ε : ℝ} {δ : ℝ≥0∞} {law : Input → PMF Output}
    (h : A.DifferentialPrivacy ε δ law) {x y : Input} (adjacent : A.neighbors x y)
    (event : Set Output) :
    (law x).toOuterMeasure event ≤ ENNReal.ofReal (Real.exp ε) * (law y).toOuterMeasure event + δ ∧
    (law y).toOuterMeasure event ≤ ENNReal.ofReal (Real.exp ε) * (law x).toOuterMeasure event + δ :=
  ⟨h.2 x y adjacent event, h.2 y x (A.symmetric adjacent) event⟩

/-- Replacement of exactly one complete record in a fixed roster. -/
def OneReplacement {n : ℕ} {Record : Type} (x y : Fin n → Record) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

theorem oneReplacement_symmetric {n : ℕ} {Record : Type} :
    Symmetric (OneReplacement (n := n) (Record := Record)) := by
  rintro x y ⟨i, different, same⟩
  exact ⟨i, Ne.symm different, fun j hj => (same j hj).symm⟩

def replacement {n : ℕ} {Record : Type}
    (witness : ∃ x y : Fin n → Record, OneReplacement x y) : Adjacency (Fin n → Record) where
  domain := Set.univ
  neighbors := OneReplacement
  symmetric := oneReplacement_symmetric
  in_domain _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  meaningful := by
    obtain ⟨x, y, h⟩ := witness
    refine ⟨x, y, h, ?_⟩
    intro eq
    obtain ⟨i, different, _⟩ := h
    exact different (congrFun eq i)

/-- Addition/removal of one record at any position, preserving other records. -/
def OneInsertion {Record : Type} (x y : List Record) : Prop :=
  ∃ before after record, x = before ++ after ∧ y = before ++ record :: after

def addRemove {Record : Type} (record : Record) : Adjacency (List Record) where
  domain := Set.univ
  neighbors x y := OneInsertion x y ∨ OneInsertion y x
  symmetric := fun _ _ h => h.symm
  in_domain _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  meaningful := ⟨[], [record], Or.inl ⟨[], [], record, rfl, rfl⟩, by simp⟩
end Adjacency

/-- Directed guarantees remain available under an explicit name. They are not
ordinary symmetric database privacy. -/
abbrev DirectedPrivacy {Input Output : Type} (ε : ℝ) (δ : ℝ≥0∞)
    (relation : Input → Input → Prop) (law : Input → PMF Output) :=
  Properties.DifferentialPrivacy ε δ relation law

end Dovetail.Privacy
