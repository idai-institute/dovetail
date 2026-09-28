import Dovetail.Finance.Stablecoin.Terra

/-! A sharp collateral frontier for full par liquidation: stressed collateral
value plus guaranteed executable buyer support must cover every outstanding
claim. No market capitalization is silently counted as spendable cash. -/
noncomputable section
namespace Dovetail.Finance.Stablecoin.Collateral
open scoped Classical

/-- `retention` is a lower bound on net cash realized per dollar of collateral,
including price loss, fees, liquidation slippage and settlement losses.
`support` is a lower bound on additional external cash, without double counting.
All resources must be available within the promised redemption horizon. -/
def RobustlyCovered (liabilities collateral retention support : ℝ) : Prop :=
  ∀ realized buyers : ℝ, retention ≤ realized → support ≤ buyers →
    liabilities ≤ realized * collateral + buyers

theorem robust_iff {liabilities collateral retention support : ℝ}
    (hc : 0 ≤ collateral) :
    RobustlyCovered liabilities collateral retention support ↔
      liabilities ≤ retention * collateral + support := by
  constructor
  · intro h; exact h retention support le_rfl le_rfl
  · intro h realized buyers hr hb
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hr hc) hb)

def minimumCollateral (liabilities retention support : ℝ) : ℝ :=
  max 0 ((liabilities - support) / retention)

/-- Necessity and sufficiency, not just a conservative sufficient ratio. -/
theorem sharp_minimum {liabilities collateral retention support : ℝ}
    (hc : 0 ≤ collateral) (hr : 0 < retention) :
    RobustlyCovered liabilities collateral retention support ↔
      minimumCollateral liabilities retention support ≤ collateral := by
  rw [robust_iff hc, minimumCollateral, max_le_iff]
  constructor
  · intro h
    exact ⟨hc, (div_le_iff₀ hr).2 (by nlinarith)⟩
  · rintro ⟨_, h⟩
    have := (div_le_iff₀ hr).1 h
    nlinarith

theorem minimum_attains {liabilities retention support : ℝ} (hr : 0 < retention) :
    RobustlyCovered liabilities (minimumCollateral liabilities retention support) retention support :=
  (sharp_minimum (le_max_left _ _) hr).2 le_rfl

/-- Zero guaranteed buying support and lossless cash require at least 100%.
This is compatible with demand collapsing entirely, without emergency buyers. -/
theorem cash_requires_full_reserves {liabilities collateral : ℝ} (hc : 0 ≤ collateral) :
    RobustlyCovered liabilities collateral 1 0 ↔ liabilities ≤ collateral := by
  rw [robust_iff hc]; simp

theorem no_collateral_requires_full_support (liabilities retention support : ℝ) :
    RobustlyCovered liabilities 0 retention support ↔ liabilities ≤ support := by
  rw [robust_iff (by norm_num : (0 : ℝ) ≤ 0)]; simp

theorem arbitrary_loss_impossible {liabilities collateral : ℝ}
    (positive : 0 < liabilities) (hc : 0 ≤ collateral) :
    ¬ RobustlyCovered liabilities collateral 0 0 := by
  rw [robust_iff hc]; simpa using not_le_of_gt positive

/-- Below the frontier there is an admissible stress state in which *every*
budget-feasible allocation of cash falls short of total par redemption. -/
theorem below_minimum_fails {liabilities collateral retention support : ℝ}
    (hc : 0 ≤ collateral) (hr : 0 < retention)
    (tooSmall : collateral < minimumCollateral liabilities retention support) :
    ∃ realized buyers : ℝ, retention ≤ realized ∧ support ≤ buyers ∧
      ∀ paid : ℝ, paid ≤ realized * collateral + buyers → paid < liabilities := by
  have notCovered : ¬ RobustlyCovered liabilities collateral retention support := by
    intro h
    exact (not_le_of_gt tooSmall) ((sharp_minimum hc hr).1 h)
  have short : retention * collateral + support < liabilities :=
    lt_of_not_ge (fun h => notCovered ((robust_iff hc).2 h))
  exact ⟨retention, support, le_rfl, le_rfl, fun paid budget => budget.trans_lt short⟩

/-- Ratios normalized to one dollar of liabilities. -/
theorem collateral_examples :
    minimumCollateral 1 1 0 = 1 ∧
    minimumCollateral 1 (4 / 5) 0 = 5 / 4 ∧
    minimumCollateral 1 (3 / 5) 0 = 5 / 3 ∧
    minimumCollateral 1 1 (3 / 10) = 7 / 10 ∧
    minimumCollateral 1 (4 / 5) (3 / 10) = 7 / 8 ∧
    minimumCollateral 1 1 1 = 0 := by
  norm_num [minimumCollateral]

/-- Liquidation after collateral has been converted to cash. Reserve cash is
spent first, then newly issued equity is sold against the outside buyer budget.
The latter is unsecured demand in the endogenous case, not hidden collateral. -/
structure Liquidation where
  claims : ℝ
  reserve : ℝ
  buyers : ℝ
  paid : ℝ

def Liquidation.Valid (s : Liquidation) : Prop :=
  0 ≤ s.claims ∧ 0 ≤ s.reserve ∧ 0 ≤ s.buyers ∧ s.claims ≤ s.reserve + s.buyers

def Liquidation.settle (s : Liquidation) (q : ℝ) : Liquidation × Bool :=
  if 0 ≤ q ∧ q ≤ s.claims then
    let fromReserve := min s.reserve q
    let fromBuyers := q - fromReserve
    (⟨s.claims - q, s.reserve - fromReserve, s.buyers - fromBuyers, s.paid + q⟩, true)
  else (s, false)

theorem Liquidation.settle_valid (s : Liquidation) (h : s.Valid) (q : ℝ) :
    (s.settle q).1.Valid := by
  unfold settle
  split
  · rename_i allowed
    rcases h with ⟨hc, hr, hb, covered⟩
    rcases allowed with ⟨hq, owned⟩
    have leReserve := min_le_left s.reserve q
    have leQ := min_le_right s.reserve q
    have nonneg : 0 ≤ min s.reserve q := le_min hr hq
    have buyerFunds : q - min s.reserve q ≤ s.buyers := by
      by_cases enough : q ≤ s.reserve
      · rw [min_eq_right enough]; linarith
      · rw [min_eq_left (le_of_not_ge enough)]; linarith
    dsimp [Valid]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact h

theorem Liquidation.cash_conservation (s : Liquidation) (q : ℝ) :
    (s.settle q).1.reserve + (s.settle q).1.buyers + (s.settle q).1.paid =
      s.reserve + s.buyers + s.paid := by
  unfold settle
  split
  · dsimp; ring
  · rfl

def Liquidation.run : Liquidation → List ℝ → Liquidation
  | s, [] => s
  | s, q :: rest => ((s.settle q).1).run rest

theorem Liquidation.run_valid (s : Liquidation) (h : s.Valid) (requests : List ℝ) :
    (s.run requests).Valid := by
  induction requests generalizing s with
  | nil => exact h
  | cons q rest ih => exact ih _ (s.settle_valid h q)

theorem Liquidation.all_claims_paid (s : Liquidation) (h : s.Valid) :
    (s.settle s.claims).2 = true ∧ (s.settle s.claims).1.claims = 0 ∧
    (s.settle s.claims).1.paid = s.paid + s.claims ∧ (s.settle s.claims).1.Valid := by
  refine ⟨?_, ?_, ?_, s.settle_valid h s.claims⟩ <;> simp [settle, h.1]

/-- Constructive sufficiency of the capital frontier: convert collateral at
any admitted stress price, then this reserve-first/equity-auction algorithm can
pay every claim at par. No capitalization value substitutes for executable bids. -/
theorem frontier_funds_liquidation {liabilities collateral retention support realized buyers : ℝ}
    (hl : 0 ≤ liabilities) (hc : 0 ≤ collateral) (hr : 0 < retention) (hs : 0 ≤ support)
    (capital : minimumCollateral liabilities retention support ≤ collateral)
    (stress : retention ≤ realized) (demand : support ≤ buyers) :
    let s : Liquidation := ⟨liabilities, realized * collateral, buyers, 0⟩
    (s.settle liabilities).2 = true ∧ (s.settle liabilities).1.claims = 0 ∧
    (s.settle liabilities).1.paid = liabilities ∧ (s.settle liabilities).1.Valid := by
  have covered := (sharp_minimum hc hr).2 capital realized buyers stress demand
  have valid : (Liquidation.mk liabilities (realized * collateral) buyers 0).Valid :=
    ⟨hl, mul_nonneg (hr.le.trans stress) hc, hs.trans demand, covered⟩
  simpa using Liquidation.all_claims_paid _ valid

/-- This connects redemption to secondary-market prices without assuming the
peg as a definition. Executable mint/redeem arbitrage plus a no-positive-profit
condition implies a price band; the accounting invariant alone does not. -/
def NoArbitrage (marketPrice friction : ℝ) : Prop :=
  1 - marketPrice ≤ friction ∧ marketPrice - 1 ≤ friction

theorem peg_band {marketPrice friction : ℝ} (h : NoArbitrage marketPrice friction) :
    1 - friction ≤ marketPrice ∧ marketPrice ≤ 1 + friction := by
  rcases h with ⟨h₁, h₂⟩
  constructor <;> linarith

theorem frictionless_peg {marketPrice : ℝ} (h : NoArbitrage marketPrice 0) : marketPrice = 1 := by
  have := peg_band h
  linarith

end Dovetail.Finance.Stablecoin.Collateral
