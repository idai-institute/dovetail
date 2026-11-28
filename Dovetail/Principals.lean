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
realized, or quantify over strategies absent from the underlying game. It is only
as strong as `equilibrium`. Pairing it with `CoversNash` proves that every pure
Nash equilibrium is good, but not that one exists: existence is only for the
declared predicate. `Specification.nash` makes the two coincide. -/
def Specification.Full (S : Specification (Outcome := Outcome) G) : Prop :=
  (∃ σ, S.equilibrium σ) ∧ ∀ σ, S.equilibrium σ → S.good (S.outcome σ)

theorem Specification.full_implies_weak {S : Specification (Outcome := Outcome) G}
    (h : S.Full) : S.Weak := by
  obtain ⟨σ, hσ⟩ := h.1
  exact ⟨σ, hσ, h.2 σ hσ⟩

/-- The specification whose solution concept is the game's own pure Nash
    equilibrium, rather than a caller-chosen predicate. -/
def Specification.nash (outcome : G.Profile → Outcome) (good : Outcome → Prop) :
    Specification (Outcome := Outcome) G :=
  ⟨G.Nash, outcome, good⟩

/-- The declared solution concept admits every Nash equilibrium of the game.
    `Full` alone trusts `equilibrium`: a predicate that only selects preferred
    profiles makes any goal fully implemented. A refinement of Nash (dominant
    strategies, subgame perfection) legitimately fails this check and must be
    justified separately. -/
def Specification.CoversNash (S : Specification (Outcome := Outcome) G) : Prop :=
  ∀ σ, G.Nash σ → S.equilibrium σ

/-- The canonical pure-Nash specification includes every pure Nash equilibrium by definition. -/
theorem Specification.nash_coversNash (outcome : G.Profile → Outcome)
    (good : Outcome → Prop) : (Specification.nash G outcome good).CoversNash :=
  fun _ h => h

/-- Full implementation under a concept that covers Nash makes every pure Nash
    equilibrium of the game good. It does not prove that a pure Nash equilibrium
    exists; `Full` only supplies an equilibrium of the declared predicate. -/
theorem Specification.Full.nash_good {S : Specification (Outcome := Outcome) G}
    (full : S.Full) (covers : S.CoversNash) :
    ∀ σ, G.Nash σ → S.good (S.outcome σ) :=
  fun σ h => full.2 σ (covers σ h)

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
