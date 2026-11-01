import Dovetail.FiniteGame
import Dovetail.Principals

namespace Dovetail.Examples.Sybil
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Strategies := Fin 2 → Fin 4

def identities (a : Strategies) (p : Fin 2) : ℕ := (a p).val + 1
abbrev game : RationalGame (Fin 2) where
  Strategy := fun _ => Fin 4
  payoff a p := 12 * (identities a p : ℚ) / (identities a 0 + identities a 1) - (a p).val

def oneEach : Strategies := ![0, 0]
def twoAgainstOne : Strategies := ![1, 0]
def threeEach : Strategies := ![2, 2]
theorem identity_splitting_profitable :
    game.payoff oneEach 0 = 6 ∧ game.payoff twoAgainstOne 0 = 7 := by decide +kernel
theorem sybil_equilibrium : game.Nash threeEach := by
  unfold RationalGame.Nash RationalGame.change game
  decide +kernel
theorem equilibrium_rent_dissipation : game.payoff threeEach 0 = 4 := by decide +kernel
theorem real_sybil_equilibrium : game.toReal.Nash threeEach := game.nash_toReal sybil_equilibrium

/-- A concrete ownership map attributes both aliases to one strategic principal. -/
def ownership : Ownership (Fin 2) (Fin 3) where
  active := Finset.univ
  owner := ![0, 0, 1]
theorem aliases_jointly_controlled :
    ownership.Controls ({0} : Set (Fin 2)) 0 ∧ ownership.Controls ({0} : Set (Fin 2)) 1 := by
  simp [ownership, Ownership.Controls]
end Dovetail.Examples.Sybil
