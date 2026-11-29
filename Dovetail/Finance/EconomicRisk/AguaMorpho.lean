import Dovetail.Prelude
import Mathlib.Tactic.Ring

/-! A real-valued model of the deployed Agua Global Carry Vault / Morpho
composition. The vault's virtual share price is a deterministic accrued factor
and does not contain external-strategy recovery. Morpho applies an LLTV to that
virtual value. Exact Solidity rounding, role behavior, strategy recovery,
liquidation execution, and deployment correspondence are checked separately. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.AguaMorpho

/-- The deployed virtual price depends on its accrued factor, not recovery. -/
def virtualPriceAtRecovery (accruedFactor _recovery : ℝ) : ℝ := accruedFactor

/-- Holds by unfolding `virtualPriceAtRecovery`, which does not read that argument. It records
the modelling choice made in the definition and is not a certified requirement. -/
theorem virtual_price_is_recovery_invariant
    (accruedFactor firstRecovery secondRecovery : ℝ) :
    virtualPriceAtRecovery accruedFactor firstRecovery =
      virtualPriceAtRecovery accruedFactor secondRecovery := by
  rfl

structure Position where
  collateralShares : ℝ
  debt : ℝ
  lltv : ℝ
  virtualPrice : ℝ
  recoveryPrice : ℝ

def Position.oracleCollateralValue (p : Position) : ℝ :=
  p.collateralShares * p.virtualPrice

def Position.recoveryCollateralValue (p : Position) : ℝ :=
  p.collateralShares * p.recoveryPrice

def Position.borrowLimit (p : Position) : ℝ :=
  p.lltv * p.oracleCollateralValue

def Position.shortfall (p : Position) : ℝ :=
  p.debt - p.recoveryCollateralValue

def Position.afterDraw (p : Position) (draw : ℝ) : Position :=
  { p with debt := p.debt + draw }

/-- With unchanged collateral recovery, every extra borrowed unit increases the
lender shortfall by one unit. -/
theorem additional_draw_increases_shortfall_one_for_one
    (p : Position) (draw : ℝ) :
    (p.afterDraw draw).shortfall - p.shortfall = draw := by
  unfold Position.afterDraw Position.shortfall Position.recoveryCollateralValue
  simp

/-- A position at the displayed limit remains healthy to the virtual oracle but
is insolvent at recovery value whenever recovery per oracle unit is below LLTV. -/
theorem deterministic_oracle_can_hide_strategy_loss
    (collateral lltv virtualPrice recoveryPrice : ℝ)
    (collateralPositive : 0 < collateral)
    (recoveryBelowLimit : recoveryPrice < lltv * virtualPrice) :
    let p : Position :=
      ⟨collateral, lltv * collateral * virtualPrice, lltv,
        virtualPrice, recoveryPrice⟩
    ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall := by
  dsimp [Position.borrowLimit, Position.oracleCollateralValue,
    Position.shortfall, Position.recoveryCollateralValue]
  constructor
  · ring_nf
    exact lt_irrefl _
  · nlinarith

/-- If recovery remains at least LLTV times the oracle price, a position that
respects its displayed limit cannot have principal shortfall. This is the exact
economic buffer supplied by a conservative LLTV. -/
theorem recovery_at_or_above_lltv_prevents_shortfall
    (p : Position)
    (collateralNonnegative : 0 ≤ p.collateralShares)
    (withinLimit : p.debt ≤ p.borrowLimit)
    (recoveryAtLeastLimit : p.lltv * p.virtualPrice ≤ p.recoveryPrice) :
    p.shortfall ≤ 0 := by
  unfold Position.shortfall Position.recoveryCollateralValue
    Position.borrowLimit Position.oracleCollateralValue at *
  have scaled := mul_le_mul_of_nonneg_left recoveryAtLeastLimit collateralNonnegative
  nlinarith

/-- A participant that can pledge collateral economically worth `recoveryPrice`
per share and borrow at the virtual-price limit externalizes the same amount as
its gross surplus. -/
def pledgedCollateralSurplus
    (collateral lltv virtualPrice recoveryPrice : ℝ) : ℝ :=
  lltv * collateral * virtualPrice - collateral * recoveryPrice

theorem pledged_surplus_eq_hidden_shortfall
    (collateral lltv virtualPrice recoveryPrice : ℝ) :
    pledgedCollateralSurplus collateral lltv virtualPrice recoveryPrice =
      collateral * (lltv * virtualPrice - recoveryPrice) := by
  unfold pledgedCollateralSurplus
  ring

theorem pledged_collateral_is_profitable_below_limit
    (collateral lltv virtualPrice recoveryPrice : ℝ)
    (collateralPositive : 0 < collateral)
    (recoveryBelowLimit : recoveryPrice < lltv * virtualPrice) :
    0 < pledgedCollateralSurplus collateral lltv virtualPrice recoveryPrice := by
  rw [pledged_surplus_eq_hidden_shortfall]
  exact mul_pos collateralPositive (sub_pos.mpr recoveryBelowLimit)

def TwentyPercentLossWitness : Prop :=
  let p : Position := ⟨100, 183 / 2, 915 / 1000, 1, 4 / 5⟩
  p.oracleCollateralValue = 100 ∧
    p.borrowLimit = 183 / 2 ∧
    p.recoveryCollateralValue = 80 ∧
    p.shortfall = 23 / 2 ∧
    ¬ p.borrowLimit < p.debt

/-- At 91.5% LLTV and 80% recovery, 100 virtual-value units can support 91.5
debt while recovering 80, leaving 11.5 principal shortfall. -/
theorem twenty_percent_loss_witness : TwentyPercentLossWitness := by
  norm_num [TwentyPercentLossWitness, Position.oracleCollateralValue,
    Position.borrowLimit, Position.recoveryCollateralValue, Position.shortfall]

end Dovetail.Finance.EconomicRisk.AguaMorpho
