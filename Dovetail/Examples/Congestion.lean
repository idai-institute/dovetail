import Dovetail.FiniteGame
import Dovetail.Principals

namespace Dovetail.Examples.Congestion
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Routes := Fin 4 → Bool

def loadA (r : Routes) : ℕ := ((List.finRange 4).filter (fun i => !r i)).length
def cost (r : Routes) (i : Fin 4) : ℕ := if r i then 3 else loadA r
def potential (r : Routes) : ℕ := loadA r * (loadA r + 1) / 2 + 3 * (4 - loadA r)
def socialCost (r : Routes) : ℕ := ((List.finRange 4).map (cost r)).sum
abbrev game : RationalGame (Fin 4) where
  Strategy := fun _ => Bool
  payoff r i := -(cost r i : ℚ)

theorem improvement_decreases : ∀ (r : Routes) (i : Fin 4) (d : Bool),
    cost (Function.update r i d) i < cost r i →
    potential (Function.update r i d) < potential r := by decide +kernel

def goodEquilibrium : Routes := ![false, false, true, true]
def badEquilibrium : Routes := ![false, false, false, true]
theorem good_nash : game.Nash goodEquilibrium := by
  unfold RationalGame.Nash RationalGame.change game
  decide +kernel
theorem bad_nash : game.Nash badEquilibrium := by
  unfold RationalGame.Nash RationalGame.change game
  decide +kernel
theorem inefficient_equilibrium :
    socialCost goodEquilibrium = 10 ∧ socialCost badEquilibrium = 12 := by decide +kernel

noncomputable def requirement : Implementation.Specification (Outcome := ℕ) game.toReal where
  equilibrium := game.toReal.Nash
  outcome := socialCost
  good := (· ≤ 10)

theorem weak_implementation : requirement.Weak :=
  ⟨goodEquilibrium, game.nash_toReal good_nash, by
    change socialCost goodEquilibrium ≤ 10
    decide⟩
theorem not_full_implementation : ¬ requirement.Full := by
  intro h
  have hb := h.2 badEquilibrium (game.nash_toReal bad_nash)
  change socialCost badEquilibrium ≤ 10 at hb
  have hc : socialCost badEquilibrium = 12 := by decide +kernel
  omega
end Dovetail.Examples.Congestion
