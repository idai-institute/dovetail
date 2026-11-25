import Dovetail.Prelude
import Mathlib.Tactic.Ring

/-! A real-valued model of the deployed Morini leveraged TRY carry / Morpho
composition. A manually reported value remains the oracle value until another
round is submitted. Morpho does not use the report timestamp. Exact feed roles,
report cadence, fund recovery, token settlement, and deployment correspondence
are checked separately. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.MoriniMorpho

/-- Between reports, the configured oracle returns the stored answer regardless
of the current underlying recovery. -/
def staleOraclePrice (storedAnswer _currentRecovery : ℝ) : ℝ := storedAnswer

/-- Holds by unfolding `staleOraclePrice`, which does not read that argument. It records
the modelling choice made in the definition and is not a certified requirement. -/
theorem stale_price_is_recovery_invariant
    (storedAnswer firstRecovery secondRecovery : ℝ) :
    staleOraclePrice storedAnswer firstRecovery =
      staleOraclePrice storedAnswer secondRecovery := by
  rfl

structure Position where
  markedCollateral : ℝ
  debt : ℝ
  lltv : ℝ
  recovery : ℝ

def Position.borrowLimit (p : Position) : ℝ := p.lltv * p.markedCollateral
def Position.recoveryValue (p : Position) : ℝ := p.recovery * p.markedCollateral
def Position.shortfall (p : Position) : ℝ := p.debt - p.recoveryValue
def Position.afterDraw (p : Position) (draw : ℝ) : Position :=
  { p with debt := p.debt + draw }

theorem additional_draw_increases_shortfall_one_for_one
    (p : Position) (draw : ℝ) :
    (p.afterDraw draw).shortfall - p.shortfall = draw := by
  unfold Position.afterDraw Position.shortfall Position.recoveryValue
  simp

/-- The LLTV is an exact recovery boundary for a maximally levered position. -/
theorem stale_oracle_hides_shortfall_below_lltv
    (collateral lltv recovery : ℝ)
    (collateralPositive : 0 < collateral)
    (recoveryBelowLltv : recovery < lltv) :
    let p : Position := ⟨collateral, lltv * collateral, lltv, recovery⟩
    ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall := by
  dsimp [Position.borrowLimit, Position.shortfall, Position.recoveryValue]
  constructor
  · exact lt_irrefl _
  · nlinarith

/-- Conversely, recovery at or above LLTV prevents lender-principal shortfall
for every position that respects the displayed limit. -/
theorem lltv_buffer_absorbs_loss
    (p : Position)
    (collateralNonnegative : 0 ≤ p.markedCollateral)
    (withinLimit : p.debt ≤ p.borrowLimit)
    (recoveryAtLeastLltv : p.lltv ≤ p.recovery) :
    p.shortfall ≤ 0 := by
  unfold Position.borrowLimit Position.shortfall Position.recoveryValue at *
  have scaled := mul_le_mul_of_nonneg_right recoveryAtLeastLltv collateralNonnegative
  nlinarith

def FiftyPercentLossWitness : Prop :=
  let p : Position := ⟨100, 125 / 2, 5 / 8, 1 / 2⟩
  p.borrowLimit = 125 / 2 ∧
    p.recoveryValue = 50 ∧
    p.shortfall = 25 / 2 ∧
    ¬ p.borrowLimit < p.debt

/-- At 62.5% LLTV and 50% recovery, 100 marked units can support 62.5 debt
while recovering 50, leaving 12.5 shortfall at the displayed limit. -/
theorem fifty_percent_loss_witness : FiftyPercentLossWitness := by
  norm_num [FiftyPercentLossWitness, Position.borrowLimit,
    Position.recoveryValue, Position.shortfall]

end Dovetail.Finance.EconomicRisk.MoriniMorpho
