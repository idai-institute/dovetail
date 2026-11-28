import Dovetail.FiniteGame

namespace Dovetail.Examples.Vickrey
abbrev Bid := Fin 4
abbrev Bids := Fin 4 → Bid

def critical (b : Bids) : Fin 4 → ℕ := ![
  max (b 1).val (max (b 2).val (b 3).val),
  max (b 0).val (max (b 2).val (b 3).val),
  max (b 0).val (max (b 1).val (b 3).val),
  max (b 0).val (max (b 1).val (b 2).val)]

def allocated (b : Bids) : Fin 4 → Bool := ![
  decide ((b 1).val ≤ (b 0).val ∧ (b 2).val ≤ (b 0).val ∧ (b 3).val ≤ (b 0).val),
  decide ((b 0).val < (b 1).val ∧ (b 2).val ≤ (b 1).val ∧ (b 3).val ≤ (b 1).val),
  decide ((b 0).val < (b 2).val ∧ (b 1).val < (b 2).val ∧ (b 3).val ≤ (b 2).val),
  decide ((b 0).val < (b 3).val ∧ (b 1).val < (b 3).val ∧ (b 2).val < (b 3).val)]

def winner (b : Bids) : Fin 4 :=
  if allocated b 0 then 0
  else if allocated b 1 then 1
  else if allocated b 2 then 2 else 3

def price (b : Bids) : ℕ := critical b (winner b)

/-- Executable fold formulation retained as an independent characterization. -/
def foldWinner (b : Bids) : Fin 4 :=
  ([1, 2, 3] : List (Fin 4)).foldl (fun w i => if b w < b i then i else w) 0

def foldPrice (b : Bids) : ℕ :=
  (List.finRange 4).foldl
    (fun p i => if i = foldWinner b then p else max p (b i).val) 0

def utility (v : Bid) (b : Bids) (i : Fin 4) : ℚ :=
  if allocated b i then (v.val : ℚ) - critical b i else 0

abbrev game (values : Bids) : RationalGame (Fin 4) where
  Strategy := fun _ => Bid
  payoff b i := utility (values i) b i

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem critical_update (b : Bids) (i : Fin 4) (x : Bid) :
    critical (Function.update b i x) i = critical b i := by
  fin_cases i <;> simp [critical, Function.update]

theorem critical_le_of_allocated (b : Bids) (i : Fin 4) (h : allocated b i) :
    critical b i ≤ (b i).val := by
  fin_cases i <;>
    simp [allocated, critical, max_le_iff] at h ⊢ <;>
    omega

theorem le_critical_of_not_allocated_update (b : Bids) (i : Fin 4) (x : Bid)
    (h : ¬allocated (Function.update b i x) i) :
    x.val ≤ critical b i := by
  by_contra hle
  apply h
  fin_cases i <;>
    simp [allocated, critical, Function.update, max_lt_iff] at hle ⊢ <;>
    omega

/-- Truthful reporting is weakly dominant: the report changes only whether the
    bidder crosses the critical price, never the critical price itself. -/
theorem dominant_truthful (v : Bid) (b : Bids) (i : Fin 4) (d : Bid) :
    utility v (Function.update b i d) i ≤
      utility v (Function.update b i v) i := by
  rw [utility, utility, critical_update, critical_update]
  by_cases hd : allocated (Function.update b i d) i
  · by_cases hv : allocated (Function.update b i v) i
    · simp [hd, hv]
    · simp [hd, hv]
      have h := le_critical_of_not_allocated_update b i v hv
      exact_mod_cast h
  · by_cases hv : allocated (Function.update b i v) i
    · simp [hd, hv]
      have h := critical_le_of_allocated (Function.update b i v) i hv
      rw [critical_update] at h
      simp only [Function.update_self] at h
      exact_mod_cast h
    · simp [hd, hv]

/-- Everyone bidding their true value is a Nash equilibrium of the Vickrey game. -/
theorem truthful_nash (v : Bids) : (game v).Nash v := by
  intro i d
  have h := dominant_truthful (v i) v i d
  simpa [game, RationalGame.change] using h

theorem truthful_real_nash (v : Bids) : (game v).toReal.Nash v :=
  (game v).nash_toReal (truthful_nash v)


/-- At most one bidder is allocated the item. -/
theorem allocated_unique (b : Bids) (i j : Fin 4)
    (hi : allocated b i) (hj : allocated b j) : i = j := by
  fin_cases i <;> fin_cases j <;>
    simp [allocated] at hi hj ⊢ <;>
    omega

theorem winner_allocated (b : Bids) : allocated b (winner b) := by
  unfold winner
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · simp [allocated] at h0 h1 h2 ⊢
    omega

/-- A bidder is allocated the item exactly when it is the winner. -/
theorem allocated_iff_winner (b : Bids) (i : Fin 4) :
    allocated b i ↔ winner b = i := by
  constructor
  · intro hi
    exact allocated_unique b (winner b) i (winner_allocated b) hi
  · intro hi
    rw [← hi]
    exact winner_allocated b

/-- The explicit allocation rule agrees with the original executable fold. -/
theorem winner_eq_fold : ∀ b : Bids, winner b = foldWinner b := by
  decide +kernel

/-- The specified critical price equals the executable fold computation. -/
theorem price_eq_fold : ∀ b : Bids, price b = foldPrice b := by
  decide +kernel

/-- The utility definition is exactly the usual winner/second-price outcome. -/
theorem utility_outcome (v : Bid) (b : Bids) (i : Fin 4) :
    utility v b i = if winner b = i then (v.val : ℚ) - price b else 0 := by
  rw [utility, price]
  by_cases h : winner b = i
  · simp [h, (allocated_iff_winner b i).2 h]
  · have hn : ¬allocated b i := fun hi => h ((allocated_iff_winner b i).1 hi)
    simp [h, hn]

theorem individual_rational (v : Bids) (i : Fin 4) : 0 ≤ utility (v i) v i := by
  rw [utility]
  by_cases h : allocated v i
  · simp [h]
    have hc := critical_le_of_allocated v i h
    exact_mod_cast hc
  · simp [h]

theorem allocated_max (b : Bids) (w i : Fin 4) (h : allocated b w) :
    (b i).val ≤ (b w).val := by
  fin_cases w <;> fin_cases i <;>
    simp [allocated] at h ⊢ <;>
    omega

theorem efficient (v : Bids) (i : Fin 4) : v i ≤ v (winner v) := by
  change (v i).val ≤ (v (winner v)).val
  exact allocated_max v (winner v) i (winner_allocated v)

def values : Bids := ![3, 2, 1, 0]
def jointDeviation : Bids := ![3, 0, 1, 0]
theorem coalition_gain :
    utility (values 0) values 0 = 1 ∧ utility (values 0) jointDeviation 0 = 2 ∧
    utility (values 1) values 1 = 0 ∧ utility (values 1) jointDeviation 1 = 0 := by
  decide +kernel

end Dovetail.Examples.Vickrey
