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

/-- Allocative efficiency of truthful bidding: the item goes to a highest value.
    This is a statement about the allocation, not about `StrategicGame.Efficient`,
    which sums bidder payoffs net of payments. -/
theorem efficient (v : Bids) (i : Fin 4) : v i ≤ v (winner v) := by
  change (v i).val ≤ (v (winner v)).val
  exact allocated_max v (winner v) i (winner_allocated v)

/-- Allocative welfare of a bid profile `b` when true values are `v`: the value of
    the bidder who receives the item. Payments are transfers to the seller and do
    not enter. -/
def allocativeWelfare (v b : Bids) : ℕ := (v (winner b)).val

/-- Truthful bidding maximizes allocative welfare over every bid profile. -/
theorem truthful_maximizes_allocative_welfare (v b : Bids) :
    allocativeWelfare v b ≤ allocativeWelfare v v := by
  unfold allocativeWelfare
  exact allocated_max v (winner v) (winner b) (winner_allocated v)

/-- The efficiency claim for the auction, with its objective stated. -/
theorem truthful_efficientFor (v : Bids) :
    (game v).toReal.EfficientFor (fun b : Bids => (allocativeWelfare v b : ℝ)) Set.univ v := by
  refine ⟨Set.mem_univ v, fun b _ => ?_⟩
  show ((allocativeWelfare v b : ℕ) : ℝ) ≤ ((allocativeWelfare v v : ℕ) : ℝ)
  exact_mod_cast truthful_maximizes_allocative_welfare v b

/-- Bidder surplus plus seller revenue equals the allocated value: the payment
    cancels. Summing bidder payoffs alone therefore understates welfare by exactly
    the revenue. -/
theorem surplus_plus_revenue (v b : Bids) :
    (∑ i, utility (v i) b i) + (price b : ℚ) = ((allocativeWelfare v b : ℕ) : ℚ) := by
  have single : (∑ i, utility (v i) b i) = utility (v (winner b)) b (winner b) := by
    refine Finset.sum_eq_single (winner b) ?_ ?_
    · intro i _ other
      show utility (v i) b i = 0
      rw [utility_outcome, if_neg (Ne.symm other)]
    · intro absent
      exact absurd (Finset.mem_univ (winner b)) absent
  rw [single, utility_outcome, if_pos (rfl : winner b = winner b)]
  exact sub_add_cancel _ _

/-- The real-valued payoff sum of the auction game is the cast of the exact one. -/
theorem welfare_eq (v b : Bids) :
    (game v).toReal.Welfare b = ((∑ i, utility (v i) b i : ℚ) : ℝ) := by
  show (∑ i : Fin 4, ((utility (v i) b i : ℚ) : ℝ)) = ((∑ i, utility (v i) b i : ℚ) : ℝ)
  exact Eq.symm (map_sum (Rat.castHom ℝ) (fun i => utility (v i) b i) Finset.univ)

/-- Once seller revenue is counted, total surplus is allocative welfare, and
    truthful bidding is efficient for it. -/
theorem truthful_efficientFor_total_surplus (v : Bids) :
    (game v).toReal.EfficientFor
      ((game v).toReal.WelfareWith fun b : Bids => (price b : ℝ)) Set.univ v := by
  have total : ∀ b : Bids,
      (game v).toReal.WelfareWith (fun b : Bids => (price b : ℝ)) b =
        ((allocativeWelfare v b : ℕ) : ℝ) := by
    intro b
    unfold StrategicGame.WelfareWith
    rw [welfare_eq]
    have identity := surplus_plus_revenue v b
    show ((∑ i, utility (v i) b i : ℚ) : ℝ) + ((price b : ℕ) : ℝ) =
      ((allocativeWelfare v b : ℕ) : ℝ)
    exact_mod_cast identity
  have same := (game v).toReal.efficientFor_congr total Set.univ v
  exact same.2 (truthful_efficientFor v)

def values : Bids := ![3, 2, 1, 0]
def jointDeviation : Bids := ![3, 0, 1, 0]
theorem coalition_gain :
    utility (values 0) values 0 = 1 ∧ utility (values 0) jointDeviation 0 = 2 ∧
    utility (values 1) values 1 = 0 ∧ utility (values 1) jointDeviation 1 = 0 := by
  decide +kernel

/-- Every bidder shades to the floor; the allocation is the truthful one. -/
def collusiveBids : Bids := ![1, 0, 0, 0]

/-- With values 3, 2, 1, 0 the low-bid profile allocates to the same bidder as
    truthful bidding, yet its bidder-payoff sum is 3 against 1. The gap is the
    seller's revenue of 2, which the payoff sum records as lost welfare. -/
theorem payoff_sum_prefers_low_bids :
    winner collusiveBids = winner values ∧
    price values = 2 ∧ price collusiveBids = 0 ∧
    (∑ i, utility (values i) values i) = 1 ∧
    (∑ i, utility (values i) collusiveBids i) = 3 := by
  decide +kernel

/-- Truthful bidding is not optimal for the bidder-payoff sum, although it is
    allocatively efficient (`truthful_efficientFor`). `StrategicGame.Efficient` is
    the wrong objective for an auction whose seller is not a player. -/
theorem truthful_not_payoff_sum_efficient :
    ¬ (game values).toReal.Efficient Set.univ values := by
  intro optimal
  have bound := optimal.2 collusiveBids (Set.mem_univ _)
  have sums := payoff_sum_prefers_low_bids
  rw [welfare_eq, welfare_eq, sums.2.2.2.1, sums.2.2.2.2] at bound
  norm_num at bound

end Dovetail.Examples.Vickrey
