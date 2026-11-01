import Dovetail.Finance.Stablecoin.Terra
import Dovetail.GameTheory
import Dovetail.Protocol.Invariant

/-! A rational run witness with two holders, an arbitrage route, external market
makers, an Anchor continuation benefit, and an oracle refreshed after each sale.
The numerical stress scenario is illustrative, not historical calibration. -/
noncomputable section
namespace Dovetail.Finance.Stablecoin.Run
open Terra Dovetail.Protocol
open scoped Classical

/-- Two UST claims face one dollar of external AMM cash after a liquidity shock. -/
def start : Terra.State := ⟨2, 1, ⟨1, 1⟩⟩
/-- An earlier state has two privately held LUNA in addition to pool inventory.
Burning those two LUNA creates the two UST claims without adding outside cash. -/
def beforeExpansion : Terra.State := ⟨0, 3, ⟨1, 1⟩⟩

theorem expansion_reaches_start : beforeExpansion.Valid ∧
    expand beforeExpansion 2 beforeExpansion.market.spot 0 = start := by
  constructor
  · norm_num [beforeExpansion, State.Valid, Pool.Valid]
  · norm_num [expand, beforeExpansion, start, Pool.spot]

def first : Terra.State := redeem start 1 start.market.spot 0
def last : Terra.State := redeem first 1 first.market.spot 0
def earlyCash : ℝ := cashOut start 1 start.market.spot 0
def lateCash : ℝ := cashOut first 1 first.market.spot 0
def sharedCash : ℝ := (earlyCash + lateCash) / 2

theorem start_valid : start.Valid := by norm_num [start, State.Valid, Pool.Valid]

theorem first_execution :
    first.ust = 1 ∧ first.luna = 2 ∧ first.market.cash = 1 / 2 ∧
    first.market.tokens = 2 ∧ first.market.spot = 1 / 4 ∧ earlyCash = 1 / 2 := by
  norm_num [first, start, redeem, minted, Pool.sell, Pool.spot, earlyCash, cashOut, Pool.proceeds]

theorem second_execution :
    last.ust = 0 ∧ last.luna = 6 ∧ last.market.cash = 1 / 6 ∧
    last.market.tokens = 6 ∧ last.market.spot = 1 / 36 ∧ lateCash = 1 / 3 := by
  norm_num [last, first, start, redeem, minted, Pool.sell, Pool.spot, lateCash,
    cashOut, Pool.proceeds]

/-- Crash here means a severe LUNA spot decline and impaired realized UST exit
value. It does not define or infer a separate UST exchange's spot price. -/
def Crash : Prop := last.market.spot < start.market.spot / 10 ∧ earlyCash + lateCash < 1

theorem crash : Crash := by
  unfold Crash
  rw [second_execution.2.2.2.2.1, first_execution.2.2.2.2.2, second_execution.2.2.2.2.2]
  norm_num [start, Pool.spot]

theorem discounted_arbitrage_loses : arbitrageProfit start 1 1 0 (3 / 4) 0 < 0 := by
  norm_num [arbitrageProfit, cashOut, start, minted, Pool.proceeds]

/-- Selling pressure repeats with an updated oracle; no stale-oracle exploit
or dishonest validator is needed for this witness. -/
def nextRedemption (s : Terra.State) : Terra.State :=
  if 1 ≤ s.ust ∧ s.market.Valid then redeem s 1 s.market.spot 0 else s

abbrev api : Interface where
  Call := Unit
  Reply _ := Unit

abbrev service : Service api := Service.deterministic start (fun _ s => (nextRedemption s, ()))
def runProgram : Program api Unit := Program.requests [(), ()]

theorem runProgram_executes : runProgram.run service = PMF.pure (last, ()) := by
  have h₁ : nextRedemption start = first := by
    simp [nextRedemption, start, State.Valid, Pool.Valid, first]
  have h₂ : nextRedemption first = last := by
    have hv : first.market.Valid := by
      norm_num [first, start, redeem, minted, Pool.sell, Pool.spot, Pool.Valid]
    simp [nextRedemption, first_execution.1, hv, last]
  change PMF.bind (PMF.pure start) _ = _
  rw [PMF.pure_bind]
  unfold service runProgram
  rw [Program.eval_requests]
  simp only [List.foldl_cons, List.foldl_nil, h₁, h₂]

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- `true` exits now; `false` waits one period. Same-time requests are ordered
by a fair lottery. All claims ultimately use the two concrete swaps above.
`carry` is a holder's net continuation utility from waiting (e.g. anticipated
Anchor yield), in cash utility units. It is a preference/belief parameter, not
new AMM cash or a guarantee of Anchor's dollar value. -/
def payoff (carry : ℝ) (actions : Fin 2 → Bool) (i : Fin 2) : ℝ :=
  if actions i then
    if actions (other i) then sharedCash else earlyCash
  else
    (if actions (other i) then lateCash else sharedCash) + carry

abbrev game (carry : ℝ) : StrategicGame (Fin 2) where
  Strategy _ := Bool
  payoff := payoff carry

def allExit : (game 0).Profile := fun _ => true
def allWait : (game 0).Profile := fun _ => false

theorem cash_values : earlyCash = 1 / 2 ∧ lateCash = 1 / 3 ∧ sharedCash = 5 / 12 := by
  refine ⟨first_execution.2.2.2.2.2, second_execution.2.2.2.2.2, ?_⟩
  norm_num [sharedCash, first_execution.2.2.2.2.2, second_execution.2.2.2.2.2]

theorem early_strictly_better {carry : ℝ} (small : carry < 1 / 12)
    (actions : (game carry).Profile) (i : Fin 2) :
    (game carry).payoff ((game carry).change actions i false) i <
      (game carry).payoff ((game carry).change actions i true) i := by
  fin_cases i <;> cases h₀ : actions 0 <;> cases h₁ : actions 1 <;>
    simp [game, StrategicGame.change, payoff, other, Function.update,
      cash_values.1, cash_values.2.1, cash_values.2.2, h₀, h₁] <;> linarith

theorem exit_dominant {carry : ℝ} (small : carry < 1 / 12) :
    (game carry).DominantProfile allExit := by
  intro i actions deviation
  cases deviation with
  | false => exact (early_strictly_better small actions i).le
  | true => exact le_rfl

theorem rational_run {carry : ℝ} (small : carry < 1 / 12) :
    (game carry).Nash allExit := (game carry).dominant_nash (exit_dominant small)

theorem unique_equilibrium {carry : ℝ} (small : carry < 1 / 12)
    (actions : (game carry).Profile) (hn : (game carry).Nash actions) : actions = allExit := by
  funext i
  cases hi : actions i with
  | true => rfl
  | false =>
    have hs := early_strictly_better small actions i
    have he : (game carry).change actions i false = actions := by
      rw [← hi]; exact (game carry).change_self actions i
    rw [he] at hs
    exact False.elim (not_lt_of_ge (hn i true) hs)

/-- The incentive conclusion changes when waiting is sufficiently valuable;
the run is conditional, not a theorem that every economy must collapse. -/
theorem waiting_equilibrium {carry : ℝ} (large : 1 / 12 ≤ carry) :
    (game carry).Nash allWait := by
  intro i deviation
  fin_cases i <;> cases deviation <;>
    simp [game, StrategicGame.change, payoff, allWait, other, Function.update,
      cash_values.1, cash_values.2.1, cash_values.2.2] <;>
    linarith

/-- A nonzero continuation benefit still permits a unique rational run and the
executed liquidation loss. This is a possibility result about the mechanism. -/
theorem reasonable_crash :
    (game (1 / 24)).Nash allExit ∧
    (∀ actions, (game (1 / 24)).Nash actions → actions = allExit) ∧
    runProgram.run service = PMF.pure (last, ()) ∧ Crash := by
  exact ⟨rational_run (by norm_num), fun actions h => unique_equilibrium (by norm_num) actions h,
    runProgram_executes, crash⟩

end Dovetail.Finance.Stablecoin.Run
