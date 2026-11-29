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

/-- A numerical price band. Deriving it from absence of profitable executable
trades requires a trading model, which this predicate does not provide. -/
def PriceBand (marketPrice friction : ℝ) : Prop :=
  1 - marketPrice ≤ friction ∧ marketPrice - 1 ≤ friction

theorem peg_band {marketPrice friction : ℝ} (h : PriceBand marketPrice friction) :
    1 - friction ≤ marketPrice ∧ marketPrice ≤ 1 + friction := by
  rcases h with ⟨h₁, h₂⟩
  constructor <;> linarith

theorem frictionless_peg {marketPrice : ℝ} (h : PriceBand marketPrice 0) : marketPrice = 1 := by
  have := peg_band h
  linarith

/-! ### Retention derived from market depth

`RobustlyCovered` takes `retention` as a constant. In the constant-product pool
of `Terra`, the fraction of spot value realized by a sale falls with the size of
the sale, so a constant is a valid lower bound only up to a sale size. The
results below derive retention from the pool, state the frontier with it, and
give the exact range on which a constant retention is admissible. -/

/-- Fraction of spot value realized when `sold` tokens are sold into pool `s`. -/
def poolRetention (s : Terra.Pool) (sold : ℝ) : ℝ := s.tokens / (s.tokens + sold)

/-- A valid pool retains a strictly positive fraction of spot value for any nonnegative sale. -/
theorem poolRetention_pos (s : Terra.Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    0 < poolRetention s sold := by
  have hd : 0 < s.tokens + sold := by linarith [h.2]
  show 0 < s.tokens / (s.tokens + sold)
  exact div_pos h.2 hd

/-- A nonnegative sale into a valid pool cannot realize more than its spot value. -/
theorem poolRetention_le_one (s : Terra.Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    poolRetention s sold ≤ 1 := by
  have hd : 0 < s.tokens + sold := by linarith [h.2]
  show s.tokens / (s.tokens + sold) ≤ 1
  rw [div_le_one hd]
  linarith

/-- Larger sales realize a strictly smaller fraction of spot value. -/
theorem poolRetention_lt (s : Terra.Pool) (h : s.Valid) {small large : ℝ}
    (hs : 0 ≤ small) (more : small < large) :
    poolRetention s large < poolRetention s small := by
  have hd : 0 < s.tokens + small := by linarith [h.2]
  show s.tokens / (s.tokens + large) < s.tokens / (s.tokens + small)
  exact div_lt_div_of_pos_left h.2 hd (by linarith)

/-- Executable proceeds are spot value scaled by the pool's own retention. -/
theorem proceeds_eq_retention (s : Terra.Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    s.proceeds sold = poolRetention s sold * (s.spot * sold) := by
  have ht : s.tokens ≠ 0 := ne_of_gt h.2
  have hd : s.tokens + sold ≠ 0 := ne_of_gt (by linarith [h.2])
  show s.cash * sold / (s.tokens + sold) =
    s.tokens / (s.tokens + sold) * (s.cash / s.tokens * sold)
  rw [div_eq_iff hd]
  have e1 : s.tokens / (s.tokens + sold) * (s.tokens + sold) = s.tokens :=
    div_mul_cancel₀ _ hd
  have e2 : s.cash / s.tokens * s.tokens = s.cash := div_mul_cancel₀ _ ht
  calc s.cash * sold
      = s.cash / s.tokens * s.tokens * sold := by rw [e2]
    _ = s.tokens / (s.tokens + sold) * (s.tokens + sold) * (s.cash / s.tokens * sold) := by
        rw [e1]; ring
    _ = s.tokens / (s.tokens + sold) * (s.cash / s.tokens * sold) * (s.tokens + sold) := by
        ring

/-- Nonnegative token sales have nonnegative spot value in a valid pool. -/
theorem spot_value_nonneg (s : Terra.Pool) (h : s.Valid) {sold : ℝ} (hs : 0 ≤ sold) :
    0 ≤ s.spot * sold := by
  have spot : 0 ≤ s.spot := by
    show 0 ≤ s.cash / s.tokens
    exact (div_pos h.1 h.2).le
  exact mul_nonneg spot hs

/-- Coverage when the collateral is `sold` pool tokens and its cash value is what
the pool pays for them, not their spot value times an assumed constant. -/
def PoolCovered (s : Terra.Pool) (liabilities sold support : ℝ) : Prop :=
  liabilities ≤ s.proceeds sold + support

/-- The linear frontier agrees with the pool exactly when its retention parameter
is the pool's retention at the liquidated size. -/
theorem poolCovered_iff_robust (s : Terra.Pool) (h : s.Valid) {liabilities sold support : ℝ}
    (hs : 0 ≤ sold) :
    PoolCovered s liabilities sold support ↔
      RobustlyCovered liabilities (s.spot * sold) (poolRetention s sold) support := by
  rw [robust_iff (spot_value_nonneg s h hs), PoolCovered, proceeds_eq_retention s h hs]

/-- The sharp frontier with retention derived from pool depth. -/
theorem pool_sharp_minimum (s : Terra.Pool) (h : s.Valid) {liabilities sold support : ℝ}
    (hs : 0 ≤ sold) :
    PoolCovered s liabilities sold support ↔
      minimumCollateral liabilities (poolRetention s sold) support ≤ s.spot * sold := by
  rw [poolCovered_iff_robust s h hs]
  exact sharp_minimum (spot_value_nonneg s h hs) (poolRetention_pos s h hs)

/-- A constant retention `r` is a valid lower bound for the pool exactly while
the sale size satisfies `r * sold ≤ (1 - r) * tokens`. Beyond that size the
constant-retention frontier overstates executable cash. -/
theorem constant_retention_valid_iff (s : Terra.Pool) (h : s.Valid) {r sold : ℝ}
    (hs : 0 ≤ sold) :
    r ≤ poolRetention s sold ↔ r * sold ≤ (1 - r) * s.tokens := by
  have hd : 0 < s.tokens + sold := by linarith [h.2]
  show r ≤ s.tokens / (s.tokens + sold) ↔ r * sold ≤ (1 - r) * s.tokens
  rw [le_div_iff₀ hd]
  constructor
  · intro bound
    nlinarith [bound]
  · intro bound
    nlinarith [bound]

/-- Constructive sufficiency with pool-derived proceeds: the reserve-first
liquidation pays every claim when the pool proceeds plus guaranteed support
cover liabilities. -/
theorem pool_funds_liquidation (s : Terra.Pool) (h : s.Valid)
    {liabilities sold support buyers : ℝ}
    (hl : 0 ≤ liabilities) (hs : 0 ≤ sold) (hsupport : 0 ≤ support)
    (covered : PoolCovered s liabilities sold support) (demand : support ≤ buyers) :
    let l : Liquidation := ⟨liabilities, s.proceeds sold, buyers, 0⟩
    (l.settle liabilities).2 = true ∧ (l.settle liabilities).1.claims = 0 ∧
    (l.settle liabilities).1.paid = liabilities ∧ (l.settle liabilities).1.Valid := by
  have reserve : 0 ≤ s.proceeds sold := by
    rw [proceeds_eq_retention s h hs]
    exact mul_nonneg (poolRetention_pos s h hs).le (spot_value_nonneg s h hs)
  have funded : liabilities ≤ s.proceeds sold + buyers := by
    have bound : liabilities ≤ s.proceeds sold + support := covered
    linarith
  have valid : (Liquidation.mk liabilities (s.proceeds sold) buyers 0).Valid :=
    ⟨hl, reserve, hsupport.trans demand, funded⟩
  simpa using Liquidation.all_claims_paid _ valid

/-- A pool with one dollar of cash per token and 100 tokens of depth. -/
def stressPool : Terra.Pool := ⟨100, 100⟩

/-- The stress-test pool has strictly positive cash and token reserves. -/
theorem stressPool_valid : stressPool.Valid :=
  ⟨by norm_num [stressPool], by norm_num [stressPool]⟩

/-- Selling 50 tokens into `stressPool` realizes two thirds of spot value. A
frontier with assumed retention 9/10 certifies 40 of liabilities as covered by
that collateral, while the pool pays 100/3 for it. -/
theorem linear_frontier_fails_under_run :
    poolRetention stressPool 50 = 2 / 3 ∧
    RobustlyCovered 40 (stressPool.spot * 50) (9 / 10) 0 ∧
    ¬ PoolCovered stressPool 40 50 0 := by
  have spot : stressPool.spot = 1 := by norm_num [stressPool, Terra.Pool.spot]
  have paid : stressPool.proceeds 50 = 100 / 3 := by
    norm_num [stressPool, Terra.Pool.proceeds]
  refine ⟨by norm_num [stressPool, poolRetention], ?_, ?_⟩
  · rw [spot, robust_iff (by norm_num : (0 : ℝ) ≤ 1 * 50)]
    norm_num
  · show ¬ (40 : ℝ) ≤ stressPool.proceeds 50 + 0
    rw [paid]
    norm_num

end Dovetail.Finance.Stablecoin.Collateral
