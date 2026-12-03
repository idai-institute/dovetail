import Dovetail.Finance.MarketMaker.Oracle
import Dovetail.Finance.MarketMaker.Rounding

/-! Ordering and composition against the pool that rounds.

The ordering results and the composition results were proved for the exact
handler. This file proves them again for the handler that rounds against the
caller, with the same markets, strategies and payoffs.

The general results need three things of a handler, and the rounding handler
has all three: a swap by one account leaves the other accounts' balances alone,
a swap returns at least its stated minimum or changes nothing, and every call
keeps the invariant. So the trader still loses at most its tolerance, the
ordering player still gains at most that, and with an oracle that never values
the first token above the external price no sequence of swaps and loans leaves
the borrower better off. A loan is rounded down as well, which only helps the
lender.

The exhibited strategies are checked again, since their payoffs change. On the
same markets the sandwich still pays with a slack minimum and still loses with
a tight one, and the attack on the spot-price oracle still pays. -/
namespace Dovetail.Finance.MarketMaker
open scoped BigOperators
open Dovetail.Protocol
set_option maxRecDepth 8192

variable {k : ℕ} {r T1 T2 L F : ℚ}

/-- A rounding swap by one account leaves every other account's token balances alone. -/
theorem Ledger.tryRoundedFirst_keeps (r : ℚ) (s : Ledger k) {who other : Fin k}
    (ne : other ≠ who) (a m : ℚ) :
    (s.tryRoundedFirst r who a m).1.first other = s.first other ∧
      (s.tryRoundedFirst r who a m).1.second other = s.second other := by
  unfold Ledger.tryRoundedFirst
  split_ifs with accept
  · exact ⟨credit_other ne _, credit_other ne _⟩
  · exact ⟨rfl, rfl⟩

/-- A rounded swap of the second token by one account leaves every other account's balances of
both tokens unchanged. -/
theorem Ledger.tryRoundedSecond_keeps (r : ℚ) (s : Ledger k) {who other : Fin k}
    (ne : other ≠ who) (b m : ℚ) :
    (s.tryRoundedSecond r who b m).1.first other = s.first other ∧
      (s.tryRoundedSecond r who b m).1.second other = s.second other := by
  unfold Ledger.tryRoundedSecond
  split_ifs with accept
  · exact ⟨credit_other ne _, credit_other ne _⟩
  · exact ⟨rfl, rfl⟩

/-- The state after a list of calls to the rounding handler. -/
def roundedPlay (r : ℚ) (calls : List (Request k)) (s : Ledger k) : Ledger k :=
  calls.foldl (fun s c => (handleRounded r c s).1) s

/-- With the fee factor in the unit interval, the rounding handler preserves the ledger's
invariant after any list of calls. -/
theorem roundedPlay_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (calls : List (Request k))
    (s : Ledger k) (h : Sound T1 T2 L F s) : Sound T1 T2 L F (roundedPlay r calls s) := by
  induction calls generalizing s with
  | nil => exact h
  | cons c rest ih => exact ih (handleRounded r c s).1 (handleRounded_sound hr0 hr1 c s h)

/-- A list of calls, run as a client program against the rounding service, ends
in `roundedPlay`. -/
theorem run_roundedScript (r : ℚ) (initial : Ledger k) (calls : List (Request k)) :
    (Program.requests (I := api k) calls).run (roundedService r initial) =
      PMF.pure (roundedPlay r calls initial, ()) := by
  change PMF.bind (PMF.pure initial) _ = _
  rw [PMF.pure_bind]
  exact Program.eval_requests (I := api k) initial (handleRounded r) calls initial

/-- Under the rounding handler, one move by the orderer leaves the trader's balances of both
tokens unchanged. -/
theorem rounded_move_keeps_trader (r : ℚ) (mv : Move) (s : Ledger 2) :
    (handleRounded r mv.request s).1.first 0 = s.first 0 ∧
      (handleRounded r mv.request s).1.second 0 = s.second 0 := by
  have other : (0 : Fin 2) ≠ 1 := by decide
  cases mv with
  | sellFirst a => exact Ledger.tryRoundedFirst_keeps r s other a 0
  | sellSecond b => exact Ledger.tryRoundedSecond_keeps r s other b 0

/-- Under the rounding handler, any list of moves by the orderer leaves the trader's balances of
both tokens unchanged. -/
theorem rounded_moves_keep_trader (r : ℚ) (moves : List Move) (s : Ledger 2) :
    (roundedPlay r (moves.map Move.request) s).first 0 = s.first 0 ∧
      (roundedPlay r (moves.map Move.request) s).second 0 = s.second 0 := by
  induction moves generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons mv rest ih =>
    have step := rounded_move_keeps_trader r mv s
    have later := ih (handleRounded r mv.request s).1
    exact ⟨later.1.trans step.1, later.2.trans step.2⟩

/-- Under the rounding handler, the trader's swap leaves the orderer's balances of both tokens
unchanged. -/
theorem rounded_victim_keeps_orderer (r : ℚ) (s : Ledger 2) (a m : ℚ) :
    (handleRounded r (.swapFirst 0 a m) s).1.first 1 = s.first 1 ∧
      (handleRounded r (.swapFirst 0 a m) s).1.second 1 = s.second 1 :=
  Ledger.tryRoundedFirst_keeps r s (by decide) a m

/-- Against the rounding pool too, the trader's call costs it at most the gap
between what it sells, at the external price, and its stated minimum. -/
theorem rounded_victim_floor (r : ℚ) (s : Ledger 2) (a m price : ℚ) (gap : m ≤ price * a) :
    worth price s 0 - (price * a - m) ≤
      worth price (handleRounded r (.swapFirst 0 a m) s).1 0 := by
  show price * s.first 0 + s.second 0 - (price * a - m) ≤
    price * (s.tryRoundedFirst r 0 a m).1.first 0 + (s.tryRoundedFirst r 0 a m).1.second 0
  unfold Ledger.tryRoundedFirst
  split_ifs with accept
  · have paid : (s.payFirst 0 a (floorOut r s.pool.first s.pool.second a)).first 0 =
        s.first 0 + -a := credit_same _ _ _
    have got : (s.payFirst 0 a (floorOut r s.pool.first s.pool.second a)).second 0 =
        s.second 0 + floorOut r s.pool.first s.pool.second a := credit_same _ _ _
    show price * s.first 0 + s.second 0 - (price * a - m) ≤
      price * (s.payFirst 0 a (floorOut r s.pool.first s.pool.second a)).first 0 +
        (s.payFirst 0 a (floorOut r s.pool.first s.pool.second a)).second 0
    rw [paid, got]
    nlinarith [accept.2.2]
  · show price * s.first 0 + s.second 0 - (price * a - m) ≤ price * s.first 0 + s.second 0
    linarith

namespace Market

/-- The state the trader's call meets in the rounding pool. -/
def roundedBefore (M : Market) (front : List Move) : Ledger 2 :=
  roundedPlay M.keep (front.map Move.request) M.start

/-- The final state in the rounding pool. -/
def roundedOutcome (M : Market) (σ : List Move × List Move) : Ledger 2 :=
  roundedPlay M.keep (σ.2.map Move.request)
    (handleRounded M.keep M.victim (M.roundedBefore σ.1)).1

/-- The ordering player's gain in the rounding pool, at the external price. -/
def roundedProfit (M : Market) (σ : List Move × List Move) : ℚ :=
  worth M.price (M.roundedOutcome σ) 1 - worth M.price M.start 1

/-- Under the rounding handler, an orderer that makes no move before or after the trader's swap
has a profit of zero. -/
theorem rounded_idle_profit (M : Market) : M.roundedProfit ([], []) = 0 := by
  have kept := rounded_victim_keeps_orderer M.keep M.start M.amount M.minimum
  show M.price * (handleRounded M.keep (.swapFirst 0 M.amount M.minimum) M.start).1.first 1 +
      (handleRounded M.keep (.swapFirst 0 M.amount M.minimum) M.start).1.second 1 -
      (M.price * M.start.first 1 + M.start.second 1) = 0
  rw [kept.1, kept.2]
  ring

/-- The trader loses at most its tolerance in the rounding pool, whatever the
ordering player does. -/
theorem rounded_trader_floor (M : Market) (σ : List Move × List Move)
    (gap : M.minimum ≤ M.price * M.amount) :
    worth M.price M.start 0 - (M.price * M.amount - M.minimum) ≤
      worth M.price (M.roundedOutcome σ) 0 := by
  have front := rounded_moves_keep_trader M.keep σ.1 M.start
  have back := rounded_moves_keep_trader M.keep σ.2
    (handleRounded M.keep M.victim (M.roundedBefore σ.1)).1
  have step : M.price * (M.roundedBefore σ.1).first 0 + (M.roundedBefore σ.1).second 0 -
      (M.price * M.amount - M.minimum) ≤
      M.price * (handleRounded M.keep M.victim (M.roundedBefore σ.1)).1.first 0 +
        (handleRounded M.keep M.victim (M.roundedBefore σ.1)).1.second 0 :=
    rounded_victim_floor M.keep (M.roundedBefore σ.1) M.amount M.minimum M.price gap
  have b1 : (M.roundedBefore σ.1).first 0 = M.start.first 0 := front.1
  have b2 : (M.roundedBefore σ.1).second 0 = M.start.second 0 := front.2
  have a1 : (M.roundedOutcome σ).first 0 =
      (handleRounded M.keep M.victim (M.roundedBefore σ.1)).1.first 0 := back.1
  have a2 : (M.roundedOutcome σ).second 0 =
      (handleRounded M.keep M.victim (M.roundedBefore σ.1)).1.second 0 := back.2
  rw [b1, b2] at step
  show M.price * M.start.first 0 + M.start.second 0 - (M.price * M.amount - M.minimum) ≤
    M.price * (M.roundedOutcome σ).first 0 + (M.roundedOutcome σ).second 0
  rw [a1, a2]
  exact step

/-- In a proper market under the rounding handler, the ledger reached by any pair of move lists
around the trader's swap satisfies the invariant if the starting ledger does. -/
theorem roundedOutcome_sound (M : Market) (proper : M.Proper) (σ : List Move × List Move)
    (h0 : Sound T1 T2 L F M.start) : Sound T1 T2 L F (M.roundedOutcome σ) :=
  roundedPlay_sound proper.keep_nonneg proper.keep_le_one _ _
    (handleRounded_sound proper.keep_nonneg proper.keep_le_one _ _
      (roundedPlay_sound proper.keep_nonneg proper.keep_le_one _ _ h0))

/-- The ordering player gains at most the trader's tolerance in the rounding
pool, whatever it does. -/
theorem rounded_orderer_bound (M : Market) (proper : M.Proper) (σ : List Move × List Move) :
    M.roundedProfit σ ≤ M.price * M.amount - M.minimum := by
  have h0 := sound_initial M.start proper.pool
    (fun i => ⟨(proper.holdings i).1, (proper.holdings i).2.1,
      le_of_eq (proper.holdings i).2.2.symm⟩)
  have h := roundedOutcome_sound M proper σ h0
  have total := pair_worth h0 h proper.aligned (fun i => (proper.holdings i).2.2)
  have floor := rounded_trader_floor M σ proper.gap
  show worth M.price (M.roundedOutcome σ) 1 - worth M.price M.start 1 ≤
    M.price * M.amount - M.minimum
  linarith

/-- The game of the ordering player against the rounding pool. -/
noncomputable abbrev roundedGame (M : Market) : StrategicGame Unit where
  Strategy := fun _ => List Move × List Move
  payoff σ i := ((M.roundedProfit (σ i) : ℚ) : ℝ)

/-- Doing nothing. -/
def roundedIdle (M : Market) : M.roundedGame.Profile := fun _ => ([], [])

/-- In the ordering game under the rounding handler, the orderer's payoff from changing from
doing nothing to any pair of move lists is the profit of that pair. -/
theorem rounded_deviation_payoff (M : Market) (i : Unit) (τ : List Move × List Move) :
    M.roundedGame.payoff (M.roundedGame.change M.roundedIdle i τ) i =
      ((M.roundedProfit τ : ℚ) : ℝ) := by
  have changed : (M.roundedGame.change M.roundedIdle i τ) i = τ := by
    simp [StrategicGame.change]
  show ((M.roundedProfit ((M.roundedGame.change M.roundedIdle i τ) i) : ℚ) : ℝ) = _
  rw [changed]

/-- In the ordering game under the rounding handler, doing nothing has a payoff of zero. -/
theorem rounded_idle_payoff (M : Market) (i : Unit) :
    M.roundedGame.payoff M.roundedIdle i = 0 := by
  show ((M.roundedProfit ([], []) : ℚ) : ℝ) = 0
  rw [rounded_idle_profit, Rat.cast_zero]

/-- Against the rounding pool too, doing nothing is an equilibrium up to the
trader's tolerance. -/
theorem rounded_idle_epsilon_nash (M : Market) (proper : M.Proper) :
    M.roundedGame.EpsilonNash (((M.price * M.amount - M.minimum : ℚ)) : ℝ) M.roundedIdle := by
  refine ⟨?_, ?_⟩
  · have room : (0 : ℚ) ≤ M.price * M.amount - M.minimum := by linarith [proper.gap]
    exact_mod_cast room
  · intro i τ
    have bound := rounded_orderer_bound M proper τ
    have cast : ((M.roundedProfit τ : ℚ) : ℝ) ≤ ((M.price * M.amount - M.minimum : ℚ) : ℝ) := by
      exact_mod_cast bound
    rw [rounded_deviation_payoff, rounded_idle_payoff, zero_add]
    exact cast

end Market

/-- With a slack minimum the sandwich is still strictly profitable. -/
theorem rounded_sandwich_profitable : 0 < slack.roundedProfit sandwich := by decide +kernel

/-- It is still paid for by the trader. -/
theorem rounded_sandwich_hurts_trader :
    (slack.roundedOutcome sandwich).second 0 < (slack.roundedOutcome ([], [])).second 0 := by
  decide +kernel

/-- With a tight minimum the trader's call is still refused and the sandwich loses. -/
theorem rounded_tight_sandwich_loses :
    tight.roundedProfit sandwich < 0 ∧ (tight.roundedOutcome sandwich).first 0 = 100 ∧
      (tight.roundedOutcome sandwich).second 0 = 0 := by
  decide +kernel

/-- Doing nothing is not an equilibrium of the slack market against the
rounding pool either. -/
theorem rounded_idle_not_nash : ¬ slack.roundedGame.Nash slack.roundedIdle := by
  intro nash
  have bound := nash () sandwich
  rw [Market.rounded_deviation_payoff, Market.rounded_idle_payoff] at bound
  have gain : (0 : ℝ) < ((slack.roundedProfit sandwich : ℚ) : ℝ) := by
    exact_mod_cast rounded_sandwich_profitable
  linarith

/-- The lender's rule with the loan rounded down to a whole amount. -/
def Ledger.tryLendRounded (ratio : ℚ) (oracle : Ledger 2 → ℚ) (s : Ledger 2) (c : ℚ) :
    Ledger 2 :=
  if roundDown c = c ∧ c ≤ s.first 0 ∧ roundDown (ratio * oracle s * c) ≤ s.second 1 then
    s.lend c (roundDown (ratio * oracle s * c))
  else s

namespace Venue

/-- A step of the combined system over the rounding pool. -/
def roundedStep (V : Venue) (s : Ledger 2) : Act → Ledger 2
  | .sellFirst a => (handleRounded V.keep (.swapFirst 0 a 0) s).1
  | .sellSecond b => (handleRounded V.keep (.swapSecond 0 b 0) s).1
  | .borrow c => s.tryLendRounded V.ratio V.oracle c

def roundedRun (V : Venue) (acts : List Act) (s : Ledger 2) : Ledger 2 :=
  acts.foldl V.roundedStep s

/-- With the pool's fee factor in the unit interval, one swap or loan in the combined system
under the rounding handler preserves the ledger's invariant. -/
theorem roundedStep_sound (V : Venue) (hk0 : 0 ≤ V.keep) (hk1 : V.keep ≤ 1) (s : Ledger 2)
    (act : Act) (h : Sound T1 T2 L F s) : Sound T1 T2 L F (V.roundedStep s act) := by
  cases act with
  | sellFirst a => exact handleRounded_sound hk0 hk1 _ s h
  | sellSecond b => exact handleRounded_sound hk0 hk1 _ s h
  | borrow c =>
    show Sound T1 T2 L F (s.tryLendRounded V.ratio V.oracle c)
    unfold Ledger.tryLendRounded
    split_ifs with accept
    · have hc : 0 ≤ c := le_of_le_of_eq (roundDown_nonneg c) accept.1
      exact Ledger.lend_sound h hc accept.2.1 (roundDown_nonneg _) accept.2.2
    · exact h

/-- With the pool's fee factor in the unit interval, every sequence of swaps and loans in the
combined system under the rounding handler preserves the ledger's invariant. -/
theorem roundedRun_sound (V : Venue) (hk0 : 0 ≤ V.keep) (hk1 : V.keep ≤ 1) (acts : List Act)
    (s : Ledger 2) (h : Sound T1 T2 L F s) : Sound T1 T2 L F (V.roundedRun acts s) := by
  induction acts generalizing s with
  | nil => exact h
  | cons act rest ih => exact ih (V.roundedStep s act) (roundedStep_sound V hk0 hk1 s act h)

/-- With a conservative oracle no step over the rounding pool makes the lender
poorer at the external price. -/
theorem roundedStep_lender (V : Venue) {price : ℚ} (hprice : 0 ≤ price) (hr0 : 0 ≤ V.ratio)
    (hr1 : V.ratio ≤ 1) (conservative : V.Conservative price) (s : Ledger 2) (act : Act) :
    worth price s 1 ≤ worth price (V.roundedStep s act) 1 := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  cases act with
  | sellFirst a =>
    have kept := Ledger.tryRoundedFirst_keeps V.keep s one a 0
    refine le_of_eq ?_
    show price * s.first 1 + s.second 1 =
      price * (s.tryRoundedFirst V.keep 0 a 0).1.first 1 +
        (s.tryRoundedFirst V.keep 0 a 0).1.second 1
    rw [kept.1, kept.2]
  | sellSecond b =>
    have kept := Ledger.tryRoundedSecond_keeps V.keep s one b 0
    refine le_of_eq ?_
    show price * s.first 1 + s.second 1 =
      price * (s.tryRoundedSecond V.keep 0 b 0).1.first 1 +
        (s.tryRoundedSecond V.keep 0 b 0).1.second 1
    rw [kept.1, kept.2]
  | borrow c =>
    show price * s.first 1 + s.second 1 ≤
      price * (s.tryLendRounded V.ratio V.oracle c).first 1 +
        (s.tryLendRounded V.ratio V.oracle c).second 1
    unfold Ledger.tryLendRounded
    split_ifs with accept
    · have hc : 0 ≤ c := le_of_le_of_eq (roundDown_nonneg c) accept.1
      have cap : roundDown (V.ratio * V.oracle s * c) ≤ price * c := by
        by_cases nonneg : 0 ≤ V.ratio * V.oracle s * c
        · have rounded := roundDown_le nonneg
          have priced := mul_le_mul_of_nonneg_left (conservative s) (mul_nonneg hr0 hc)
          have margin := mul_nonneg (mul_nonneg hprice hc) (sub_nonneg.mpr hr1)
          nlinarith [rounded, priced, margin]
        · have nothing : roundDown (V.ratio * V.oracle s * c) = 0 :=
            roundDown_eq_zero (by linarith)
          rw [nothing]
          exact mul_nonneg hprice hc
      have gotFirst : (s.lend c (roundDown (V.ratio * V.oracle s * c))).first 1 =
          s.first 1 + c := by
        show credit (credit s.first 0 (-c)) 1 c 1 = s.first 1 + c
        rw [credit_same, credit_other one]
      have gotSecond : (s.lend c (roundDown (V.ratio * V.oracle s * c))).second 1 =
          s.second 1 + -(roundDown (V.ratio * V.oracle s * c)) := by
        show credit (credit s.second 0 (roundDown (V.ratio * V.oracle s * c))) 1
          (-(roundDown (V.ratio * V.oracle s * c))) 1 =
            s.second 1 + -(roundDown (V.ratio * V.oracle s * c))
        rw [credit_same, credit_other one]
      rw [gotFirst, gotSecond]
      nlinarith [cap]
    · exact le_refl _

/-- Under the rounding handler, if the lender's oracle never values the first token above a
nonnegative external price and its loan-to-value ratio is in the unit interval, no sequence of
swaps and loans leaves the lender worth less at that price. -/
theorem roundedRun_lender (V : Venue) {price : ℚ} (hprice : 0 ≤ price) (hr0 : 0 ≤ V.ratio)
    (hr1 : V.ratio ≤ 1) (conservative : V.Conservative price) (acts : List Act)
    (s : Ledger 2) : worth price s 1 ≤ worth price (V.roundedRun acts s) 1 := by
  induction acts generalizing s with
  | nil => exact le_refl _
  | cons act rest ih =>
    exact le_trans (roundedStep_lender V hprice hr0 hr1 conservative s act)
      (ih (V.roundedStep s act))

/-- Incentives compose over the rounding pool under the same condition: with a
conservative oracle, no sequence of swaps and loans leaves the borrower better
off at the external price. -/
theorem rounded_attacker_bound (V : Venue) (start : Ledger 2) (price : ℚ)
    (safe : V.Safe start price) (acts : List Act) :
    worth price (V.roundedRun acts start) 0 ≤ worth price start 0 := by
  have h0 := sound_initial start safe.pool
    (fun i => ⟨(safe.holdings i).1, (safe.holdings i).2.1, le_of_eq (safe.holdings i).2.2.symm⟩)
  have h := roundedRun_sound V safe.keep_nonneg safe.keep_le_one acts start h0
  have pair := pair_worth h0 h safe.aligned (fun i => (safe.holdings i).2.2)
  have price_pos := price_pos_of_aligned safe.pool safe.aligned
  have lender := roundedRun_lender V price_pos.le safe.ratio_nonneg safe.ratio_le_one
    safe.conservative acts start
  linarith

end Venue

/-- Against the spot-price oracle the attack still pays over the rounding pool. -/
theorem rounded_oracle_attack :
    worth 1 bank 0 < worth 1 (spotVenue.roundedRun attack bank) 0 := by
  decide +kernel

/-- It is still paid for by the lender. -/
theorem rounded_oracle_attack_cost :
    worth 1 (spotVenue.roundedRun attack bank) 1 < worth 1 bank 1 := by
  decide +kernel

/-- Against the fixed oracle nothing the borrower does over the rounding pool
is profitable. -/
theorem rounded_fixed_venue_resists (acts : List Act) :
    worth 1 (fixedVenue.roundedRun acts bank) 0 ≤ worth 1 bank 0 :=
  Venue.rounded_attacker_bound fixedVenue bank 1 fixed_safe acts

end Dovetail.Finance.MarketMaker
