import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Terra's mint/burn accounting and an external constant-product LUNA/cash
market. Oracle face value is distinct from executable cash proceeds. This is an
economic abstraction, not a refinement of Terra Core or a replay of May 2022. -/
noncomputable section
namespace Dovetail.Finance.Stablecoin.Terra

/-- External buyers' cash and market makers' LUNA inventory; neither is the
virtual liquidity pool used by Terra's market module to compute its spread. -/
structure Pool where
  cash : ℝ
  tokens : ℝ
  deriving DecidableEq

def Pool.Valid (s : Pool) : Prop := 0 < s.cash ∧ 0 < s.tokens
def Pool.spot (s : Pool) : ℝ := s.cash / s.tokens
def Pool.proceeds (s : Pool) (sold : ℝ) : ℝ := s.cash * sold / (s.tokens + sold)
def Pool.sell (s : Pool) (sold : ℝ) : Pool :=
  ⟨s.cash * s.tokens / (s.tokens + sold), s.tokens + sold⟩

theorem Pool.sell_valid (s : Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    (s.sell sold).Valid := by
  exact ⟨div_pos (mul_pos h.1 h.2) (by linarith [h.2]), by dsimp [sell]; linarith [h.2]⟩

theorem Pool.cash_conservation (s : Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    (s.sell sold).cash + s.proceeds sold = s.cash := by
  have hd : s.tokens + sold ≠ 0 := ne_of_gt (by linarith [h.2])
  dsimp [sell, proceeds]
  field_simp

theorem Pool.constant_product (s : Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    (s.sell sold).cash * (s.sell sold).tokens = s.cash * s.tokens := by
  have hd : s.tokens + sold ≠ 0 := ne_of_gt (by linarith [h.2])
  exact div_mul_cancel₀ _ hd

theorem Pool.proceeds_lt_cash (s : Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    s.proceeds sold < s.cash := by
  have hc := s.cash_conservation h hs
  have hp := (s.sell_valid h hs).1
  linarith

theorem Pool.sale_lowers_spot (s : Pool) (h : s.Valid) {sold : ℝ} (hs : 0 < sold) :
    (s.sell sold).spot < s.spot := by
  have ht : 0 < s.tokens + sold := by linarith [h.2]
  have hc : (s.sell sold).cash < s.cash := by
    have hp : 0 < s.proceeds sold := div_pos (mul_pos h.1 hs) ht
    linarith [s.cash_conservation h hs.le]
  change (s.sell sold).cash / (s.tokens + sold) < s.cash / s.tokens
  exact lt_trans (div_lt_div_of_pos_right hc ht)
    (div_lt_div_of_pos_left h.1 h.2 (by linarith))

theorem Pool.proceeds_mono (s : Pool) (h : s.Valid) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : s.proceeds a ≤ s.proceeds b := by
  have hda : 0 < s.tokens + a := by linarith [h.2]
  have hdb : 0 < s.tokens + b := by linarith [h.2]
  apply (div_le_div_iff₀ hda hdb).2
  nlinarith [mul_nonneg (mul_pos h.1 h.2).le (sub_nonneg.mpr hab)]

/-- Any finite sequence of equity sales, not only the two-holder example. -/
def Pool.liquidate : Pool → List ℝ → Pool × ℝ
  | s, [] => (s, 0)
  | s, q :: rest =>
      let out := (s.sell q).liquidate rest
      (out.1, s.proceeds q + out.2)

theorem Pool.liquidate_budget (s : Pool) (h : s.Valid) (sales : List ℝ)
    (nonneg : ∀ q ∈ sales, 0 ≤ q) :
    (s.liquidate sales).1.Valid ∧
    (s.liquidate sales).1.cash + (s.liquidate sales).2 = s.cash := by
  induction sales generalizing s with
  | nil => exact ⟨h, by simp [liquidate]⟩
  | cons q rest ih =>
      have hq : 0 ≤ q := nonneg q (by simp)
      have tail := ih (s.sell q) (s.sell_valid h hq) (fun a ha => nonneg a (by simp [ha]))
      refine ⟨tail.1, ?_⟩
      have current := s.cash_conservation h hq
      change ((s.sell q).liquidate rest).1.cash +
        (s.proceeds q + ((s.sell q).liquidate rest).2) = s.cash
      linarith [tail.2]

theorem Pool.liquidate_lt_cash (s : Pool) (h : s.Valid) (sales : List ℝ)
    (nonneg : ∀ q ∈ sales, 0 ≤ q) : (s.liquidate sales).2 < s.cash := by
  have result := s.liquidate_budget h sales nonneg
  linarith [result.1.1, result.2]

/-- Nominal dollars of LUNA delivered after an abstract spread. This parameter
can include the virtual-pool spread, minimum spread, and capacity friction. -/
def minted (face oracle spread : ℝ) : ℝ := face * (1 - spread) / oracle

theorem oracle_value {face oracle spread : ℝ} (hp : oracle ≠ 0) :
    oracle * minted face oracle spread = face * (1 - spread) := by
  dsimp [minted]; field_simp

theorem lower_oracle_mints_more {face low high : ℝ}
    (hq : 0 < face) (hl : 0 < low) (hh : low < high) :
    minted face high 0 < minted face low 0 := by
  simpa [minted] using div_lt_div_of_pos_left hq hl hh

/-- Even a finite redemption can mint any prescribed positive number of LUNA
when the oracle price is sufficiently small. -/
theorem unbounded_minting {face bound : ℝ} (hq : 0 < face) (hb : 0 < bound) :
    ∃ oracle : ℝ, 0 < oracle ∧ minted face oracle 0 = bound := by
  refine ⟨face / bound, div_pos hq hb, ?_⟩
  dsimp [minted]
  field_simp
  norm_num

structure State where
  ust : ℝ
  luna : ℝ
  market : Pool
  deriving DecidableEq

def State.Valid (s : State) : Prop :=
  0 ≤ s.ust ∧ 0 ≤ s.luna ∧ s.market.Valid ∧ s.market.tokens ≤ s.luna

/-- Holder/arbitrageur burns UST, receives newly minted LUNA, then sells it to
external market makers. Fresh oracle and zero spread are deliberately favorable
special cases, not assumptions of the definition. -/
def redeem (s : State) (face oracle spread : ℝ) : State :=
  ⟨s.ust - face, s.luna + minted face oracle spread,
    s.market.sell (minted face oracle spread)⟩

def cashOut (s : State) (face oracle spread : ℝ) : ℝ :=
  s.market.proceeds (minted face oracle spread)

/-- Expansion burns privately held LUNA to issue UST. No external cash enters
the pool merely because oracle-priced LUNA was burned. -/
def expand (s : State) (burn oracle spread : ℝ) : State :=
  ⟨s.ust + burn * oracle * (1 - spread), s.luna - burn, s.market⟩

theorem expansion_adds_no_cash (s : State) (burn oracle spread : ℝ) :
    (expand s burn oracle spread).market.cash = s.market.cash := rfl

theorem redeem_valid (s : State) (h : s.Valid) {face oracle spread : ℝ}
    (hq : 0 ≤ face) (available : face ≤ s.ust) (hp : 0 < oracle)
    (hf : spread ≤ 1) : (redeem s face oracle spread).Valid := by
  have hm : 0 ≤ minted face oracle spread := by
    exact div_nonneg (mul_nonneg hq (by linarith)) hp.le
  refine ⟨sub_nonneg.mpr available, add_nonneg h.2.1 hm,
    s.market.sell_valid h.2.2.1 hm, ?_⟩
  change s.market.tokens + minted face oracle spread ≤ s.luna + minted face oracle spread
  linarith [h.2.2.2]

/-- With a perfectly current oracle and no fees, executable dollars depend on
external cash depth, not on the number of LUNA that can be printed. -/
theorem fresh_oracle_cashOut (s : State) (h : s.market.Valid) {face : ℝ} (hq : 0 ≤ face) :
    cashOut s face s.market.spot 0 = s.market.cash * face / (s.market.cash + face) := by
  have hc : s.market.cash ≠ 0 := ne_of_gt h.1
  have hx : s.market.tokens ≠ 0 := ne_of_gt h.2
  have hsum : s.market.cash + face ≠ 0 := ne_of_gt (by linarith [h.1])
  have hm : 0 ≤ minted face s.market.spot 0 := by
    simp only [minted, sub_zero, mul_one]
    exact div_nonneg hq (div_pos h.1 h.2).le
  have hd : s.market.tokens + minted face s.market.spot 0 ≠ 0 :=
    ne_of_gt (by linarith [h.2])
  apply (div_eq_iff hd).2
  dsimp [minted, Pool.spot]
  field_simp
  ring

theorem redemption_shortfall (s : State) (h : s.market.Valid) {face : ℝ} (hq : 0 < face) :
    cashOut s face s.market.spot 0 < face := by
  rw [fresh_oracle_cashOut s h hq.le]
  apply (div_lt_iff₀ (by linarith [h.1] : 0 < s.market.cash + face)).2
  nlinarith [sq_pos_of_pos hq]

theorem spread_cannot_fix_shortfall (s : State) (h : s.market.Valid) {face spread : ℝ}
    (hq : 0 < face) (hf : 0 ≤ spread) (hf₁ : spread ≤ 1) :
    cashOut s face s.market.spot spread < face := by
  have hp : 0 < s.market.spot := div_pos h.1 h.2
  have hm : 0 ≤ minted face s.market.spot spread :=
    div_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hf₁)) hp.le
  have le : minted face s.market.spot spread ≤ minted face s.market.spot 0 := by
    apply (div_le_div_iff_of_pos_right hp).2
    nlinarith
  exact lt_of_le_of_lt (s.market.proceeds_mono h hm le) (redemption_shortfall s h hq)

/-- Idealized, initially balanced virtual pools: their constant-product quote
delivers B*q/(B+q) nominal dollars before converting to LUNA. This virtual B is
not the external cash in `Pool`. Actual Terra tracked imbalance and recovery. -/
def virtualQuote (base face : ℝ) : ℝ := base * face / (base + face)

theorem virtual_spread_positive {base face : ℝ} (hb : 0 < base) (hq : 0 < face) :
    0 < virtualQuote base face ∧ virtualQuote base face < face := by
  have hd : 0 < base + face := add_pos hb hq
  refine ⟨div_pos (mul_pos hb hq) hd, (div_lt_iff₀ hd).2 ?_⟩
  nlinarith [sq_pos_of_pos hq]

theorem virtual_spread_grows {base small large : ℝ} (hb : 0 < base)
    (hs : 0 < small) (hl : small < large) :
    base / (base + large) < base / (base + small) :=
  div_lt_div_of_pos_left hb (add_pos hb hs) (by linarith)

/-- Buying discounted UST need not be a profitable peg-restoring trade. -/
def arbitrageProfit (s : State) (face oracle spread ustPrice cost : ℝ) : ℝ :=
  cashOut s face oracle spread - face * ustPrice - cost

/-- A stock of outside cash bounds cumulative realized payouts, regardless of
token issuance, oracle choices, or how that cash is distributed among holders. -/
theorem no_universal_par_exit {liabilities reserves buyerCash paid : ℝ}
    (budget : paid ≤ reserves + buyerCash) (short : reserves + buyerCash < liabilities) :
    paid < liabilities := lt_of_le_of_lt budget short

theorem endogenous_zero_demand {liabilities paid : ℝ}
    (positive : 0 < liabilities) (no_external_value : paid ≤ 0) : paid < liabilities := by
  exact lt_of_le_of_lt no_external_value positive

/-- Anchor is abstracted as UST custody plus a separately funded yield budget;
moving principal out of Anchor does not itself burn UST or create cash. -/
structure Anchor where
  deposits : ℝ
  yieldBudget : ℝ

def Anchor.withdraw (a : Anchor) (principal : ℝ) : Anchor :=
  { a with deposits := a.deposits - principal }

def Anchor.payYield (a : Anchor) (reward : ℝ) : Anchor :=
  { a with yieldBudget := a.yieldBudget - reward }

theorem anchor_yield_needs_funding (a : Anchor) {reward : ℝ}
    (overspent : a.yieldBudget < reward) : (a.payYield reward).yieldBudget < 0 := by
  dsimp [Anchor.payYield]; linarith

/-- Finite rescue cash can enlarge the exit budget but cannot promise par once
outstanding claims exceed rescue cash plus executable external buying power. -/
theorem rescue_insufficient {liabilities rescue depth paid : ℝ}
    (h : paid ≤ rescue + depth) (short : rescue + depth < liabilities) :
    paid < liabilities := no_universal_par_exit h short

end Dovetail.Finance.Stablecoin.Terra
