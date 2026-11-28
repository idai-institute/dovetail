import Dovetail.FiniteGame

namespace Dovetail.Examples.PostedPrice
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Choices := Fin 2 → Bool

def utility (v c : Fin 5) (a : Choices) (i : Fin 2) : ℚ :=
  if a 0 && a 1 then if i = 0 then (v.val : ℚ) - 2 else 2 - c.val else 0
def truthful (v c : Fin 5) : Choices := ![decide (2 ≤ v.val), decide (c.val ≤ 2)]
abbrev game (v c : Fin 5) : RationalGame (Fin 2) where
  Strategy := fun _ => Bool
  payoff := utility v c

/-- Accepting exactly when trading at the posted price gives nonnegative surplus is a dominant strategy for
both sides. -/
theorem dominant : ∀ (v c : Fin 5) (a : Choices) (i : Fin 2) (d : Bool),
    utility v c (Function.update a i d) i ≤
    utility v c (Function.update a i (truthful v c i)) i := by decide +kernel

/-- Following the recommendation never gives negative utility. -/
theorem individual_rational : ∀ (v c : Fin 5) (i : Fin 2),
    0 ≤ utility v c (truthful v c) i := by decide +kernel

/-- Both sides following the recommendation is a Nash equilibrium. -/
theorem truthful_nash (v c : Fin 5) : (game v c).Nash (truthful v c) := by
  intro i d
  simpa [game, RationalGame.change] using dominant v c (truthful v c) i d

/-- At the fixed price some gains from trade are missed: with buyer value 1 and seller cost 0 the
buyer declines and gets utility 0. -/
theorem gains_from_trade_missed :
    (0 : ℕ) < 1 ∧ truthful 1 0 0 = false ∧ utility 1 0 (truthful 1 0) 0 = 0 := by decide +kernel
end Dovetail.Examples.PostedPrice
