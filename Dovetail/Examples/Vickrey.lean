import Dovetail.FiniteGame

namespace Dovetail.Examples.Vickrey
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Bid := Fin 4
abbrev Bids := Fin 4 → Bid

def winner (b : Bids) : Fin 4 :=
  ([1, 2, 3] : List (Fin 4)).foldl (fun w i => if b w < b i then i else w) 0
def price (b : Bids) : ℕ :=
  (List.finRange 4).foldl (fun p i => if i = winner b then p else max p (b i).val) 0
def utility (v : Bid) (b : Bids) (i : Fin 4) : ℚ :=
  if winner b = i then (v.val : ℚ) - price b else 0
def game (values : Bids) : RationalGame (Fin 4) where
  Strategy := fun _ => Bid
  payoff b i := utility (values i) b i

/-- Own values, other reports, ties, and every admissible misreport are quantified. -/
theorem dominant_truthful : ∀ (v : Bid) (b : Bids) (i : Fin 4) (d : Bid),
    utility v (Function.update b i d) i ≤ utility v (Function.update b i v) i := by decide +kernel

theorem truthful_nash (v : Bids) : (game v).Nash v := by
  intro i d
  have h := dominant_truthful (v i) v i d
  simpa [game, RationalGame.change] using h

theorem truthful_real_nash (v : Bids) : (game v).toReal.Nash v :=
  (game v).nash_toReal (truthful_nash v)

theorem individual_rational : ∀ (v : Bids) (i : Fin 4), 0 ≤ utility (v i) v i := by decide +kernel
theorem efficient : ∀ (v : Bids) (i : Fin 4), v i ≤ v (winner v) := by decide +kernel

def values : Bids := ![3, 2, 1, 0]
def jointDeviation : Bids := ![3, 0, 1, 0]
theorem coalition_gain :
    utility (values 0) values 0 = 1 ∧ utility (values 0) jointDeviation 0 = 2 ∧
    utility (values 1) values 1 = 0 ∧ utility (values 1) jointDeviation 1 = 0 := by decide +kernel
end Dovetail.Examples.Vickrey
