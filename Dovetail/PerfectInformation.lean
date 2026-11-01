import Dovetail.GameTheory

/-! Pure subgame perfection for a terminating deterministic public-state game.
Continuation payoffs are computed from the game's transitions. Strategies can
condition on the entire declared public state. For history-dependent play the
state must retain the relevant history; chance and imperfect information belong
to `FiniteExtensive` instead. -/
namespace Dovetail

structure RankedGame (Player : Type) where
  State : Type
  Action : Player → Type
  initial : State
  turn : State → Player
  terminal : State → Bool
  step : (s : State) → Action (turn s) → State
  rank : State → ℕ
  decreases : ∀ s a, terminal s = false → rank (step s a) < rank s
  utility : State → Player → ℝ

namespace RankedGame
variable {Player : Type} (G : RankedGame Player)
abbrev Profile := (i : Player) → G.State → G.Action i

def finish (σ : G.Profile) (s : G.State) : ℕ → G.State
  | 0 => s
  | fuel + 1 => if G.terminal s then s else
      finish σ (G.step s (σ (G.turn s) s)) fuel

theorem finish_terminal (σ : G.Profile) (fuel : ℕ) (s : G.State)
    (enough : G.rank s ≤ fuel) : G.terminal (G.finish σ s fuel) = true := by
  induction fuel generalizing s with
  | zero =>
    change G.terminal s = true
    cases hs : G.terminal s with
    | false => have := G.decreases s (σ (G.turn s) s) hs; omega
    | true => rfl
  | succ fuel ih =>
    simp only [finish]
    cases hs : G.terminal s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (G.step s (σ (G.turn s) s)) (by have := G.decreases s (σ (G.turn s) s) hs; omega)
    | true => simpa using hs

noncomputable abbrev gameAt (s : G.State) : StrategicGame Player where
  Strategy i := G.State → G.Action i
  payoff σ i := G.utility (G.finish σ s (G.rank s)) i

/-- Every declared public state, including off-path states, uses the same actual
    transition system and terminal utilities. Terminal states impose no choices. -/
def SubgamePerfect (σ : G.Profile) : Prop := ∀ s, (G.gameAt s).Nash σ

end RankedGame
end Dovetail
