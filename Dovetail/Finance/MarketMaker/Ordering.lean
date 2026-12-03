import Dovetail.Finance.MarketMaker.Aligned
import Dovetail.GameTheory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! Ordering power over a market maker.

Two accounts use the pool. Account 0 is a trader who sells a fixed amount of the
first token with a stated minimum output. Account 1 belongs to a player who
decides which of its own swaps run before the trader's call and which after.
A strategy is a pair of lists of swaps, and the payoff is the exact change in
the value of account 1 at an external price. The outcome of a strategy is the
state after running the corresponding list of requests as a client program.

Three general results hold for every strategy: the trader's loss is at most the
gap between the value it sells and its stated minimum; calls placed after the
trader's do not touch the trader's balances; and the ordering player gains at
most that same gap. Doing nothing is therefore an equilibrium up to the trader's
tolerance. On a concrete market with a slack minimum, trading before and after
the trader is strictly profitable, so doing nothing is not an equilibrium; with a
tight minimum the same strategy loses. The ordering player's own swaps carry no
minimum, and deposits and withdrawals are not among its moves. -/
namespace Dovetail.Finance.MarketMaker
open scoped BigOperators
open Dovetail.Protocol
set_option maxRecDepth 8192

variable {k : ℕ} {r T1 T2 L F : ℚ}

/-- Crediting one account leaves every other account's entry unchanged. -/
theorem credit_other {f : Fin k → ℚ} {who i : Fin k} (ne : i ≠ who) (δ : ℚ) :
    credit f who δ i = f i :=
  (congrArg (fun z => f i + z) (ite_eq_right ne)).trans (add_zero _)

/-- Crediting an account adds the amount to that account's entry. -/
theorem credit_same (f : Fin k → ℚ) (who : Fin k) (δ : ℚ) : credit f who δ who = f who + δ :=
  congrArg (fun z => f who + z) (ite_eq_left rfl)

/-- A swap by one account leaves every other account's token balances alone. -/
theorem Ledger.trySwapFirst_keeps (r : ℚ) (s : Ledger k) {who other : Fin k}
    (ne : other ≠ who) (a m : ℚ) :
    (s.trySwapFirst r who a m).1.first other = s.first other ∧
      (s.trySwapFirst r who a m).1.second other = s.second other := by
  unfold Ledger.trySwapFirst
  split_ifs with accept
  · exact ⟨credit_other ne _, credit_other ne _⟩
  · exact ⟨rfl, rfl⟩

/-- A swap of the second token by one account leaves every other account's balances of both
tokens unchanged. -/
theorem Ledger.trySwapSecond_keeps (r : ℚ) (s : Ledger k) {who other : Fin k}
    (ne : other ≠ who) (b m : ℚ) :
    (s.trySwapSecond r who b m).1.first other = s.first other ∧
      (s.trySwapSecond r who b m).1.second other = s.second other := by
  unfold Ledger.trySwapSecond
  split_ifs with accept
  · exact ⟨credit_other ne _, credit_other ne _⟩
  · exact ⟨rfl, rfl⟩

/-- The state after a list of calls. -/
def play (r : ℚ) (calls : List (Request k)) (s : Ledger k) : Ledger k :=
  calls.foldl (fun s c => (handle r c s).1) s

/-- Running one list of calls and then another gives the same state as running the two lists
joined. -/
theorem play_append (r : ℚ) (xs ys : List (Request k)) (s : Ledger k) :
    play r (xs ++ ys) s = play r ys (play r xs s) := by
  unfold play
  rw [List.foldl_append]

/-- With the fee factor in the unit interval, the handler preserves the ledger's invariant after
any list of calls. -/
theorem play_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (calls : List (Request k)) (s : Ledger k)
    (h : Sound T1 T2 L F s) : Sound T1 T2 L F (play r calls s) := by
  induction calls generalizing s with
  | nil => exact h
  | cons c rest ih => exact ih (handle r c s).1 (handle_sound hr0 hr1 c s h)

/-- A list of calls, run as a client program against the service, ends in `play`. -/
theorem run_script (r : ℚ) (initial : Ledger k) (calls : List (Request k)) :
    (Program.requests (I := api k) calls).run (service r initial) =
      PMF.pure (play r calls initial, ()) := by
  change PMF.bind (PMF.pure initial) _ = _
  rw [PMF.pure_bind]
  exact Program.eval_requests (I := api k) initial (handle r) calls initial

/-- A swap by the ordering player, account 1, with no minimum. -/
inductive Move where
  | sellFirst (amount : ℚ)
  | sellSecond (amount : ℚ)

def Move.request : Move → Request 2
  | .sellFirst a => .swapFirst 1 a 0
  | .sellSecond b => .swapSecond 1 b 0

/-- The value of one account's tokens at an external price. -/
def worth (price : ℚ) (s : Ledger 2) (i : Fin 2) : ℚ := price * s.first i + s.second i

/-- One move by the ordering player leaves the trader's balances of both tokens unchanged. -/
theorem move_keeps_trader (r : ℚ) (mv : Move) (s : Ledger 2) :
    (handle r mv.request s).1.first 0 = s.first 0 ∧
      (handle r mv.request s).1.second 0 = s.second 0 := by
  have other : (0 : Fin 2) ≠ 1 := by decide
  cases mv with
  | sellFirst a => exact Ledger.trySwapFirst_keeps r s other a 0
  | sellSecond b => exact Ledger.trySwapSecond_keeps r s other b 0

/-- Any list of moves by the ordering player leaves the trader's balances of both tokens
unchanged. -/
theorem moves_keep_trader (r : ℚ) (moves : List Move) (s : Ledger 2) :
    (play r (moves.map Move.request) s).first 0 = s.first 0 ∧
      (play r (moves.map Move.request) s).second 0 = s.second 0 := by
  induction moves generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons mv rest ih =>
    have step := move_keeps_trader r mv s
    have later := ih (handle r mv.request s).1
    exact ⟨later.1.trans step.1, later.2.trans step.2⟩

/-- The trader's swap leaves the ordering player's balances of both tokens unchanged. -/
theorem victim_keeps_orderer (r : ℚ) (s : Ledger 2) (a m : ℚ) :
    (handle r (.swapFirst 0 a m) s).1.first 1 = s.first 1 ∧
      (handle r (.swapFirst 0 a m) s).1.second 1 = s.second 1 :=
  Ledger.trySwapFirst_keeps r s (by decide) a m

/-- The trader's call costs it at most the gap between what it sells, at the
external price, and its stated minimum, in every state. -/
theorem victim_floor (r : ℚ) (s : Ledger 2) (a m price : ℚ) (gap : m ≤ price * a) :
    worth price s 0 - (price * a - m) ≤ worth price (handle r (.swapFirst 0 a m) s).1 0 := by
  show price * s.first 0 + s.second 0 - (price * a - m) ≤
    price * (s.trySwapFirst r 0 a m).1.first 0 + (s.trySwapFirst r 0 a m).1.second 0
  unfold Ledger.trySwapFirst
  split_ifs with accept
  · have paid : (s.swapFirst r 0 a).first 0 = s.first 0 + -a := credit_same _ _ _
    have got : (s.swapFirst r 0 a).second 0 =
        s.second 0 + output r s.pool.first s.pool.second a := credit_same _ _ _
    show price * s.first 0 + s.second 0 - (price * a - m) ≤
      price * (s.swapFirst r 0 a).first 0 + (s.swapFirst r 0 a).second 0
    rw [paid, got]
    nlinarith [accept.2.2]
  · show price * s.first 0 + s.second 0 - (price * a - m) ≤ price * s.first 0 + s.second 0
    linarith

/-- A market: the fee, the starting state, the trader's sale and its minimum,
and the external price. -/
structure Market where
  keep : ℚ
  start : Ledger 2
  amount : ℚ
  minimum : ℚ
  price : ℚ

namespace Market

/-- The trader's call. -/
def victim (M : Market) : Request 2 := .swapFirst 0 M.amount M.minimum

/-- The state the trader's call meets. -/
def before (M : Market) (front : List Move) : Ledger 2 :=
  play M.keep (front.map Move.request) M.start

/-- The final state: the ordering player's first list, the trader's call, its second list. -/
def outcome (M : Market) (σ : List Move × List Move) : Ledger 2 :=
  play M.keep (σ.2.map Move.request) (handle M.keep M.victim (M.before σ.1)).1

/-- The ordering player's gain at the external price. -/
def profit (M : Market) (σ : List Move × List Move) : ℚ :=
  worth M.price (M.outcome σ) 1 - worth M.price M.start 1

/-- Conditions for the general results: a fee between nothing and everything, a
valid pool aligned with the external price, no negative balance, no shares held
by the two accounts, and a minimum no greater than the value sold. -/
structure Proper (M : Market) : Prop where
  keep_nonneg : 0 ≤ M.keep
  keep_le_one : M.keep ≤ 1
  pool : M.start.pool.Valid
  holdings : ∀ i, 0 ≤ M.start.first i ∧ 0 ≤ M.start.second i ∧ M.start.stake i = 0
  aligned : M.price * M.start.pool.first = M.start.pool.second
  gap : M.minimum ≤ M.price * M.amount

/-- The outcome of a strategy is the state after running, from the market's starting state, the
ordering player's first list, the trader's call and the second list as one list of calls. -/
theorem outcome_eq_play (M : Market) (σ : List Move × List Move) :
    M.outcome σ =
      play M.keep (σ.1.map Move.request ++ [M.victim] ++ σ.2.map Move.request) M.start := by
  rw [play_append, play_append] <;> rfl

/-- Doing nothing earns nothing. -/
theorem idle_profit (M : Market) : M.profit ([], []) = 0 := by
  have kept := victim_keeps_orderer M.keep M.start M.amount M.minimum
  show M.price * (handle M.keep (.swapFirst 0 M.amount M.minimum) M.start).1.first 1 +
      (handle M.keep (.swapFirst 0 M.amount M.minimum) M.start).1.second 1 -
      (M.price * M.start.first 1 + M.start.second 1) = 0
  rw [kept.1, kept.2]
  ring

/-- The trader loses at most its tolerance, whatever the ordering player does. -/
theorem trader_floor (M : Market) (σ : List Move × List Move)
    (gap : M.minimum ≤ M.price * M.amount) :
    worth M.price M.start 0 - (M.price * M.amount - M.minimum) ≤
      worth M.price (M.outcome σ) 0 := by
  have front := moves_keep_trader M.keep σ.1 M.start
  have back := moves_keep_trader M.keep σ.2 (handle M.keep M.victim (M.before σ.1)).1
  have step : M.price * (M.before σ.1).first 0 + (M.before σ.1).second 0 -
      (M.price * M.amount - M.minimum) ≤
      M.price * (handle M.keep M.victim (M.before σ.1)).1.first 0 +
        (handle M.keep M.victim (M.before σ.1)).1.second 0 :=
    victim_floor M.keep (M.before σ.1) M.amount M.minimum M.price gap
  have b1 : (M.before σ.1).first 0 = M.start.first 0 := front.1
  have b2 : (M.before σ.1).second 0 = M.start.second 0 := front.2
  have a1 : (M.outcome σ).first 0 = (handle M.keep M.victim (M.before σ.1)).1.first 0 := back.1
  have a2 : (M.outcome σ).second 0 = (handle M.keep M.victim (M.before σ.1)).1.second 0 :=
    back.2
  rw [b1, b2] at step
  show M.price * M.start.first 0 + M.start.second 0 - (M.price * M.amount - M.minimum) ≤
    M.price * (M.outcome σ).first 0 + (M.outcome σ).second 0
  rw [a1, a2]
  exact step

/-- Calls placed after the trader's do not change what the trader ends with. -/
theorem back_keeps_trader (M : Market) (front back : List Move) :
    (M.outcome (front, back)).first 0 = (M.outcome (front, [])).first 0 ∧
      (M.outcome (front, back)).second 0 = (M.outcome (front, [])).second 0 :=
  moves_keep_trader M.keep back (handle M.keep M.victim (M.before front)).1

/-- In a proper market, the outcome of every strategy satisfies the invariant if the starting
state does. -/
theorem outcome_sound (M : Market) (proper : M.Proper) (σ : List Move × List Move)
    (h0 : Sound T1 T2 L F M.start) : Sound T1 T2 L F (M.outcome σ) :=
  play_sound proper.keep_nonneg proper.keep_le_one _ _
    (handle_sound proper.keep_nonneg proper.keep_le_one _ _
      (play_sound proper.keep_nonneg proper.keep_le_one _ _ h0))

/-- The two accounts are together worth no more than at the start. -/
theorem total_worth (M : Market) (proper : M.Proper) (σ : List Move × List Move) :
    worth M.price (M.outcome σ) 0 + worth M.price (M.outcome σ) 1 ≤
      worth M.price M.start 0 + worth M.price M.start 1 := by
  have valid := proper.pool
  have h0 := sound_initial M.start valid
    (fun i => ⟨(proper.holdings i).1, (proper.holdings i).2.1,
      le_of_eq (proper.holdings i).2.2.symm⟩)
  have h := outcome_sound M proper σ h0
  have noStake : ∑ i, M.start.stake i = 0 := Finset.sum_eq_zero (fun i _ => (proper.holdings i).2.2)
  have price_pos : 0 < M.price := by
    by_contra negative
    have flipped := mul_nonneg (neg_nonneg.mpr (not_lt.mp negative)) valid.1.le
    linarith [proper.aligned, valid.2.1]
  have locked : 0 ≤ M.start.pool.shares - ∑ i, M.start.stake i := by
    rw [noStake]
    linarith [valid.2.2]
  have bound := wealth_le h0 h proper.aligned locked
  have startTokens : ∑ i, (M.price * M.start.first i + M.start.second i) =
      M.price * M.start.first 0 + M.start.second 0 +
        (M.price * M.start.first 1 + M.start.second 1) := Fin.sum_univ_two _
  have endTokens : ∑ i, (M.price * (M.outcome σ).first i + (M.outcome σ).second i) =
      M.price * (M.outcome σ).first 0 + (M.outcome σ).second 0 +
        (M.price * (M.outcome σ).first 1 + (M.outcome σ).second 1) := Fin.sum_univ_two _
  have startWealth : M.start.wealth M.price =
      ∑ i, (M.price * M.start.first i + M.start.second i) +
        (∑ i, M.start.stake i) * M.start.pool.claim M.price := rfl
  have endWealth : (M.outcome σ).wealth M.price =
      ∑ i, (M.price * (M.outcome σ).first i + (M.outcome σ).second i) +
        (∑ i, (M.outcome σ).stake i) * (M.outcome σ).pool.claim M.price := rfl
  have stakes : 0 ≤ ∑ i, (M.outcome σ).stake i :=
    Finset.sum_nonneg (fun i _ => (h.holdings i).2.2)
  have claim : 0 ≤ (M.outcome σ).pool.claim M.price :=
    div_nonneg (add_nonneg (mul_nonneg price_pos.le h.pool.1.le) h.pool.2.1.le) h.pool.2.2.le
  have extra := mul_nonneg stakes claim
  rw [startWealth, endWealth, noStake, zero_mul, add_zero, startTokens, endTokens] at bound
  show M.price * (M.outcome σ).first 0 + (M.outcome σ).second 0 +
      (M.price * (M.outcome σ).first 1 + (M.outcome σ).second 1) ≤
    M.price * M.start.first 0 + M.start.second 0 +
      (M.price * M.start.first 1 + M.start.second 1)
  linarith

/-- The ordering player gains at most the trader's tolerance, whatever it does. -/
theorem orderer_bound (M : Market) (proper : M.Proper) (σ : List Move × List Move) :
    M.profit σ ≤ M.price * M.amount - M.minimum := by
  have total := total_worth M proper σ
  have floor := trader_floor M σ proper.gap
  show worth M.price (M.outcome σ) 1 - worth M.price M.start 1 ≤
    M.price * M.amount - M.minimum
  linarith

/-- The game of the ordering player: a strategy is the two lists of its swaps,
and the payoff is its exact gain. -/
noncomputable abbrev game (M : Market) : StrategicGame Unit where
  Strategy := fun _ => List Move × List Move
  payoff σ i := ((M.profit (σ i) : ℚ) : ℝ)

/-- Doing nothing. -/
def idle (M : Market) : M.game.Profile := fun _ => ([], [])

/-- In the ordering game, the ordering player's payoff from changing from doing nothing to any
strategy is that strategy's profit. -/
theorem deviation_payoff (M : Market) (i : Unit) (τ : List Move × List Move) :
    M.game.payoff (M.game.change M.idle i τ) i = ((M.profit τ : ℚ) : ℝ) := by
  have changed : (M.game.change M.idle i τ) i = τ := by simp [StrategicGame.change]
  show ((M.profit ((M.game.change M.idle i τ) i) : ℚ) : ℝ) = _
  rw [changed]

/-- In the ordering game, doing nothing has a payoff of zero. -/
theorem idle_payoff (M : Market) (i : Unit) : M.game.payoff M.idle i = 0 := by
  show ((M.profit ([], []) : ℚ) : ℝ) = 0
  rw [idle_profit, Rat.cast_zero]

/-- Doing nothing is an equilibrium up to the trader's tolerance: no strategy of
the ordering player gains more than the gap between the value sold and the
stated minimum. -/
theorem idle_epsilon_nash (M : Market) (proper : M.Proper) :
    M.game.EpsilonNash (((M.price * M.amount - M.minimum : ℚ)) : ℝ) M.idle := by
  refine ⟨?_, ?_⟩
  · have room : (0 : ℚ) ≤ M.price * M.amount - M.minimum := by linarith [proper.gap]
    exact_mod_cast room
  · intro i τ
    have bound := orderer_bound M proper τ
    have cast : ((M.profit τ : ℚ) : ℝ) ≤ ((M.price * M.amount - M.minimum : ℚ) : ℝ) := by
      exact_mod_cast bound
    rw [deviation_payoff, idle_payoff, zero_add]
    exact cast

end Market

/-- A market with a slack minimum: a pool of 1000 of each token and a fee of
three parts in a thousand; the trader sells 100 and accepts any output. -/
def slack : Market where
  keep := 997 / 1000
  start := ⟨⟨1000, 1000, 1000⟩, ![100, 200], ![0, 100], ![0, 0]⟩
  amount := 100
  minimum := 0
  price := 1

/-- The same market with a tight minimum, just under the undisturbed output. -/
def tight : Market := { slack with minimum := 90 }

/-- Trade before the trader in the same direction, then back afterwards. -/
def sandwich : List Move × List Move := ([.sellFirst 100], [.sellSecond 90])

/-- Trade only after the trader, against the price move it caused. -/
def backrun : List Move × List Move := ([], [.sellSecond 50])

/-- The market with a slack minimum meets the conditions of the general results. -/
theorem slack_proper : slack.Proper where
  keep_nonneg := by decide +kernel
  keep_le_one := by decide +kernel
  pool := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  holdings := by decide +kernel
  aligned := by decide +kernel
  gap := by decide +kernel

/-- The market with a tight minimum meets the conditions of the general results. -/
theorem tight_proper : tight.Proper where
  keep_nonneg := by decide +kernel
  keep_le_one := by decide +kernel
  pool := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  holdings := by decide +kernel
  aligned := by decide +kernel
  gap := by decide +kernel

/-- With a slack minimum the sandwich is strictly profitable. -/
theorem sandwich_profitable : 0 < slack.profit sandwich := by decide +kernel

/-- It is paid for by the trader, who receives less than if left alone. -/
theorem sandwich_hurts_trader :
    (slack.outcome sandwich).second 0 < (slack.outcome ([], [])).second 0 := by
  decide +kernel

/-- With a tight minimum the trader's call is refused and the same sandwich loses. -/
theorem tight_sandwich_loses :
    tight.profit sandwich < 0 ∧ (tight.outcome sandwich).first 0 = 100 ∧
      (tight.outcome sandwich).second 0 = 0 := by
  decide +kernel

/-- Trading only afterwards is also profitable, and costs the trader nothing. -/
theorem backrun_profitable :
    0 < slack.profit backrun ∧
      (slack.outcome backrun).second 0 = (slack.outcome ([], [])).second 0 := by
  decide +kernel

/-- Doing nothing is not an equilibrium of the slack market. -/
theorem idle_not_nash : ¬ slack.game.Nash slack.idle := by
  intro nash
  have bound := nash () sandwich
  rw [Market.deviation_payoff, Market.idle_payoff] at bound
  have gain : (0 : ℝ) < ((slack.profit sandwich : ℚ) : ℝ) := by
    exact_mod_cast sandwich_profitable
  linarith

end Dovetail.Finance.MarketMaker
