import Dovetail.GameTheory
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

noncomputable section
namespace Dovetail
open scoped BigOperators

/-- Protocol identities live in state; strategic players are economic principals.
    The identity universe may be infinite, with finitely many active identities. -/
structure Ownership (Principal Identity : Type) where
  active : Finset Identity
  owner : Identity → Principal

namespace Ownership
variable {Principal Identity : Type} [DecidableEq Principal]
  (O : Ownership Principal Identity)

def Controls (coalition : Set Principal) (id : Identity) : Prop :=
  id ∈ O.active ∧ O.owner id ∈ coalition

def reward (identityReward : Identity → ℝ) (principal : Principal) : ℝ :=
  ∑ id ∈ O.active, if O.owner id = principal then identityReward id else 0

theorem total_reward [Fintype Principal] (r : Identity → ℝ) :
    (∑ p, O.reward r p) = ∑ id ∈ O.active, r id := by
  unfold reward
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro id _
  simp

theorem same_owner_control {C : Set Principal} {i j : Identity}
    (hi : i ∈ O.active) (hj : j ∈ O.active) (h : O.owner i = O.owner j) :
    O.Controls C i ↔ O.Controls C j := by simp [Controls, hi, hj, h]

/-- New identities created by a coalition must be attributed to that coalition;
    identities of outsiders cannot disappear or change owner. -/
def AdmissibleChange (N : Ownership Principal Identity) (C : Set Principal) : Prop :=
  (∀ id ∈ N.active, id ∉ O.active → N.owner id ∈ C) ∧
  (∀ id ∈ O.active, O.owner id ∉ C → id ∈ N.active ∧ N.owner id = O.owner id) ∧
  (∀ id ∈ O.active, id ∈ N.active → O.owner id ∈ C → N.owner id ∈ C)

end Ownership

namespace Implementation
variable {Player Outcome : Type} (G : StrategicGame Player)

/-- The solution concept is explicit: Nash, SPE, correlated equilibrium, or a
    chosen bounded-rationality predicate may have different implementation results. -/
structure Specification where
  equilibrium : G.Profile → Prop
  outcome : G.Profile → Outcome
  good : Outcome → Prop

/-- Some equilibrium realizes an accepted outcome under the declared solution concept. -/
def Specification.Weak (S : Specification (Outcome := Outcome) G) : Prop :=
  ∃ σ, S.equilibrium σ ∧ S.good (S.outcome σ)
/-- Equilibria exist and every equilibrium realizes an accepted outcome. This
implements a goal predicate; it does not assert that every accepted outcome is
realized, or quantify over strategies absent from the underlying game. -/
def Specification.Full (S : Specification (Outcome := Outcome) G) : Prop :=
  (∃ σ, S.equilibrium σ) ∧ ∀ σ, S.equilibrium σ → S.good (S.outcome σ)

theorem Specification.full_implies_weak {S : Specification (Outcome := Outcome) G}
    (h : S.Full) : S.Weak := by
  obtain ⟨σ, hσ⟩ := h.1
  exact ⟨σ, hσ, h.2 σ hσ⟩

/-- Every concrete equilibrium must be represented, and concrete equilibrium
    existence must be established; honest-profile equivalence alone is insufficient. -/
theorem transport_full {C A : StrategicGame Player}
    (SC : Specification (Outcome := Outcome) C)
    (SA : Specification (Outcome := Outcome) A)
    (represent : C.Profile → A.Profile)
    (equilibria : ∀ σ, SC.equilibrium σ → SA.equilibrium (represent σ))
    (outcomes : ∀ σ, SC.equilibrium σ →
      SA.good (SA.outcome (represent σ)) → SC.good (SC.outcome σ))
    (existsConcrete : ∃ σ, SC.equilibrium σ) (full : SA.Full) : SC.Full :=
  ⟨existsConcrete, fun σ hσ => outcomes σ hσ (full.2 _ (equilibria σ hσ))⟩

end Implementation
end Dovetail
