import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-valued model of the deployed ynRWAx / Euler valuation and
liquidation composition. Euler values collateral at the ERC-4626 accounting
conversion while liquidators can realize only market or final recovery value.
Deployment state, Curve depth, rounding, and legal recovery are checked
separately. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.YnrwaxEuler

structure Position where
  oraclePrice : ℝ
  recoveryPrice : ℝ
  borrowLtv : ℝ
  liquidationLtv : ℝ
  maxDiscount : ℝ
  collateral : ℝ
  debt : ℝ

def Position.oracleValue (p : Position) : ℝ := p.collateral * p.oraclePrice
def Position.recoveryValue (p : Position) : ℝ := p.collateral * p.recoveryPrice
def Position.borrowLimit (p : Position) : ℝ := p.borrowLtv * p.oracleValue
def Position.liquidationLimit (p : Position) : ℝ := p.liquidationLtv * p.oracleValue
def Position.shortfall (p : Position) : ℝ := p.debt - p.recoveryValue

/-- Market proceeds from collateral quoted for a full-debt liquidation when the
protocol grants its maximum discount against the accounting oracle. -/
def Position.liquidationMarketProceeds (p : Position) : ℝ :=
  p.debt * p.recoveryPrice / ((1 - p.maxDiscount) * p.oraclePrice)

def Position.liquidatorProfit (p : Position) : ℝ :=
  p.liquidationMarketProceeds - p.debt

def Position.discountAcquisitionProfit (p : Position) : ℝ :=
  p.borrowLimit - p.recoveryValue

theorem hidden_insolvency_at_liquidation_limit
    (oraclePrice recoveryPrice liquidationLtv collateral : ℝ)
    (collateralPositive : 0 < collateral)
    (priceGap : recoveryPrice < liquidationLtv * oraclePrice) :
    let p : Position :=
      ⟨oraclePrice, recoveryPrice, liquidationLtv, liquidationLtv, 0,
        collateral, liquidationLtv * collateral * oraclePrice⟩
    ¬ p.liquidationLimit < p.debt ∧ 0 < p.shortfall := by
  dsimp [Position.liquidationLimit, Position.oracleValue, Position.shortfall,
    Position.recoveryValue]
  constructor
  · ring_nf
    exact lt_irrefl _
  · nlinarith

theorem acquisition_profit_equals_lender_shortfall_at_limit
    (p : Position) (atLimit : p.debt = p.borrowLimit) :
    p.discountAcquisitionProfit = p.shortfall := by
  unfold Position.discountAcquisitionProfit Position.shortfall
  rw [atLimit]

theorem discounted_acquisition_is_profitable
    (p : Position) (collateralPositive : 0 < p.collateral)
    (priceGap : p.recoveryPrice < p.borrowLtv * p.oraclePrice) :
    0 < p.discountAcquisitionProfit := by
  unfold Position.discountAcquisitionProfit Position.borrowLimit
    Position.oracleValue Position.recoveryValue
  nlinarith

/-- A maximum 5% protocol discount cannot make liquidation profitable when
realizable value is more than 5% below the accounting oracle. -/
theorem liquidation_unprofitable_below_discounted_oracle
    (p : Position)
    (debtPositive : 0 < p.debt)
    (oraclePositive : 0 < p.oraclePrice)
    (discountBelowOne : p.maxDiscount < 1)
    (marketBelowQuote : p.recoveryPrice < (1 - p.maxDiscount) * p.oraclePrice) :
    p.liquidatorProfit < 0 := by
  have denominatorPositive : 0 < (1 - p.maxDiscount) * p.oraclePrice :=
    mul_pos (sub_pos.mpr discountBelowOne) oraclePositive
  have proceedsBelowDebt :
      p.debt * p.recoveryPrice / ((1 - p.maxDiscount) * p.oraclePrice) < p.debt := by
    rw [div_lt_iff₀ denominatorPositive]
    nlinarith
  unfold Position.liquidatorProfit Position.liquidationMarketProceeds
  linarith

def CurrentPriceWitness : Prop :=
  let p : Position :=
    ⟨1096788 / 1000000, 65886 / 100000, 3 / 4, 4 / 5, 1 / 20,
      100, 822591 / 10000⟩
  p.borrowLimit = p.debt ∧
    p.recoveryValue = 32943 / 500 ∧
    p.shortfall = 163731 / 10000 ∧
    p.discountAcquisitionProfit = 163731 / 10000 ∧
    p.recoveryPrice < (1 - p.maxDiscount) * p.oraclePrice

/-- At the dated accounting and marginal Curve prices, 100 collateral units
support 82.2591 USDC at 75% LTV but mark to 65.886 USDC, a 16.3731 shortfall. -/
theorem current_price_witness : CurrentPriceWitness := by
  norm_num [CurrentPriceWitness, Position.borrowLimit, Position.oracleValue,
    Position.recoveryValue, Position.shortfall, Position.discountAcquisitionProfit]

end Dovetail.Finance.EconomicRisk.YnrwaxEuler
