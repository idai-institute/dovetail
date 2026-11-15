import Dovetail.GameTheory
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation

namespace Dovetail

/-- Exact rational payoffs keep finite equilibrium certificates reducible in the
    kernel. `toReal` connects them to the existing general strategic-game API. -/
structure RationalGame (Player : Type) where
  Strategy : Player → Type
  payoff : ((i : Player) → Strategy i) → Player → ℚ

namespace RationalGame
variable {Player : Type} [DecidableEq Player] (G : RationalGame Player)
abbrev Profile := (i : Player) → G.Strategy i
def change (σ : G.Profile) (i : Player) (τ : G.Strategy i) : G.Profile := Function.update σ i τ
def Nash (σ : G.Profile) : Prop := ∀ i τ, G.payoff (G.change σ i τ) i ≤ G.payoff σ i

instance [Fintype Player] [∀ i, Fintype (G.Strategy i)] (σ : G.Profile) : Decidable (G.Nash σ) :=
  inferInstanceAs (Decidable (∀ i τ, G.payoff (G.change σ i τ) i ≤ G.payoff σ i))

noncomputable abbrev toReal : StrategicGame Player where
  Strategy := G.Strategy
  payoff σ i := (G.payoff σ i : ℝ)

theorem change_toReal (σ : G.Profile) (i : Player) (τ : G.Strategy i) :
    G.toReal.change σ i τ = G.change σ i τ := by
  classical
  funext j
  by_cases h : j = i
  · subst j; simp [StrategicGame.change, change]
  · simp [StrategicGame.change, change, h]

theorem nash_toReal {σ : G.Profile} (h : G.Nash σ) : G.toReal.Nash σ := by
  intro i τ
  rw [G.change_toReal]
  change (G.payoff (G.change σ i τ) i : ℝ) ≤ (G.payoff σ i : ℝ)
  exact_mod_cast h i τ

end RationalGame
end Dovetail
