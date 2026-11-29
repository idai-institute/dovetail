import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-valued model of the deployed USD3 / Pendle PT / Morpho
composition. A private-credit write-off is absorbed first by a junior buffer.
The direct USD3 oracle changes only after the vault report. The PT oracle is a
deterministic time discount and does not contain USD3 recovery. Integer
rounding, authority behavior, transaction ordering, and deployment
correspondence are checked separately. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Usd3PendleMorpho

structure LossState where
  grossAssets : ℝ
  juniorBuffer : ℝ
  writeoff : ℝ

def LossState.Valid (s : LossState) : Prop :=
  0 ≤ s.juniorBuffer ∧ s.juniorBuffer < s.writeoff ∧
    s.writeoff < s.grossAssets

/-- Senior USD3 recovery after a write-off larger than the junior buffer. -/
def LossState.seniorRecovery (s : LossState) : ℝ :=
  (s.grossAssets - s.writeoff) / (s.grossAssets - s.juniorBuffer)

/-- Fractional senior loss is exactly the write-off left after the junior
buffer, divided by the senior assets that existed before the loss. -/
theorem senior_loss_eq_residual_writeoff (s : LossState) (valid : s.Valid) :
    1 - s.seniorRecovery =
      (s.writeoff - s.juniorBuffer) /
        (s.grossAssets - s.juniorBuffer) := by
  have denominatorPositive : 0 < s.grossAssets - s.juniorBuffer := by
    rcases valid with ⟨bufferNonnegative, bufferBelowWriteoff, writeoffBelowAssets⟩
    linarith
  have denominatorNonzero : s.grossAssets - s.juniorBuffer ≠ 0 :=
    ne_of_gt denominatorPositive
  unfold LossState.seniorRecovery
  field_simp [denominatorNonzero]
  ring

theorem senior_recovery_between_zero_and_one (s : LossState) (valid : s.Valid) :
    0 < s.seniorRecovery ∧ s.seniorRecovery < 1 := by
  rcases valid with ⟨bufferNonnegative, bufferBelowWriteoff, writeoffBelowAssets⟩
  have denominatorPositive : 0 < s.grossAssets - s.juniorBuffer := by
    linarith
  constructor
  · exact div_pos (sub_pos.mpr writeoffBelowAssets) denominatorPositive
  · apply (div_lt_one denominatorPositive).mpr
    linarith

/-- The direct USD3 oracle continues to expose the stored pre-report price. -/
def directOracleBeforeReport (storedPrice : ℝ) : ℝ := storedPrice

/-- Recoverable direct USD3 value once the economic loss exists. -/
def directFairPrice (storedPrice recovery : ℝ) : ℝ := storedPrice * recovery

theorem direct_price_gap_before_report
    (storedPrice : ℝ) (s : LossState) (valid : s.Valid) :
    directOracleBeforeReport storedPrice -
        directFairPrice storedPrice s.seniorRecovery =
      storedPrice * (s.writeoff - s.juniorBuffer) /
        (s.grossAssets - s.juniorBuffer) := by
  rw [show directOracleBeforeReport storedPrice -
      directFairPrice storedPrice s.seniorRecovery =
      storedPrice * (1 - s.seniorRecovery) by
        unfold directOracleBeforeReport directFairPrice
        ring]
  rw [senior_loss_eq_residual_writeoff s valid]
  ring

/-- A deterministic PT feed is a function of its time discount only. -/
def ptOraclePrice (timeDiscount : ℝ) : ℝ := timeDiscount

def ptOracleAtRecovery (timeDiscount _recovery : ℝ) : ℝ :=
  ptOraclePrice timeDiscount

/-- One PT converted at a cached PY index returns this many SY units. -/
def syOutPerPt (pyIndex : ℝ) : ℝ := 1 / pyIndex

/-- If the pre-loss SY value was `pyIndex`, a senior recovery fraction scales
the USDC value of each SY to this amount. -/
def impairedSyValue (pyIndex recovery : ℝ) : ℝ := pyIndex * recovery

def ptRedemptionValue (pyIndex recovery : ℝ) : ℝ :=
  syOutPerPt pyIndex * impairedSyValue pyIndex recovery

/-- A nonzero cached PY index cancels out of PT redemption. It fixes the SY
quantity; it does not protect the USDC value against negative USD3 yield. -/
theorem pt_redemption_tracks_usd3_recovery
    (pyIndex recovery : ℝ) (indexNonzero : pyIndex ≠ 0) :
    ptRedemptionValue pyIndex recovery = recovery := by
  unfold ptRedemptionValue syOutPerPt impairedSyValue
  field_simp [indexNonzero]

/-- Changing USD3 recovery does not change a time-only PT oracle. This holds by
unfolding `ptOracleAtRecovery`, which does not read recovery; it records the
modelling choice made in the definition and is not a certified requirement. -/
theorem time_only_oracle_is_recovery_invariant
    (timeDiscount firstRecovery secondRecovery : ℝ) :
    ptOracleAtRecovery timeDiscount firstRecovery =
      ptOracleAtRecovery timeDiscount secondRecovery := by
  rfl

structure Position where
  collateral : ℝ
  debt : ℝ
  lltv : ℝ
  oraclePrice : ℝ
  fairPrice : ℝ

def Position.oracleCollateralValue (p : Position) : ℝ :=
  p.collateral * p.oraclePrice

def Position.fairCollateralValue (p : Position) : ℝ :=
  p.collateral * p.fairPrice

def Position.borrowLimit (p : Position) : ℝ :=
  p.lltv * p.oracleCollateralValue

/-- Signed shortfall. It is positive precisely when debt exceeds realizable
collateral value. -/
def Position.shortfall (p : Position) : ℝ :=
  p.debt - p.fairCollateralValue

def Position.afterDraw (p : Position) (draw : ℝ) : Position :=
  { p with debt := p.debt + draw }

/-- Residual value that a non-recourse borrower can recover after repaying the
debt. A negative residual is floored at zero because the borrower can abandon
the posted collateral. -/
def Position.ownerEquity (p : Position) : ℝ :=
  max (p.fairCollateralValue - p.debt) 0

/-- Cash received from a draw plus the change in recoverable collateral
equity, before interest, transaction costs, reputation, or external recourse. -/
def Position.incrementalDrawPayoff (p : Position) (draw : ℝ) : ℝ :=
  draw + (p.afterDraw draw).ownerEquity - p.ownerEquity

/-- Once a position is economically underwater, every additional dollar drawn
through the stale oracle increases the lender shortfall by one dollar. -/
theorem additional_draw_increases_shortfall_one_for_one
    (p : Position) (draw : ℝ) :
    (p.afterDraw draw).shortfall - p.shortfall = draw := by
  unfold Position.afterDraw Position.shortfall Position.fairCollateralValue
  simp

/-- If true recovery per collateral unit is below the stale displayed
borrowing value, a solvent non-recourse borrower that draws to the displayed
limit obtains exactly the collateral amount times that price gap. Current debt
cancels: it determines the draw size and the equity surrendered by equal and
opposite amounts. -/
theorem max_draw_payoff_eq_stale_value_gap
    (collateral debt lltv oraclePrice fairPrice : ℝ)
    (collateralPositive : 0 < collateral)
    (currentlySolvent : debt ≤ collateral * fairPrice)
    (fairBelowDisplayedLimit : fairPrice < lltv * oraclePrice) :
    let p : Position :=
      ⟨collateral, debt, lltv, oraclePrice, fairPrice⟩
    let draw := p.borrowLimit - p.debt
    p.incrementalDrawPayoff draw =
        collateral * (lltv * oraclePrice - fairPrice) ∧
      0 < p.incrementalDrawPayoff draw := by
  dsimp [Position.incrementalDrawPayoff, Position.afterDraw,
    Position.ownerEquity, Position.borrowLimit,
    Position.oracleCollateralValue, Position.fairCollateralValue]
  have fairValueBelowLimit :
      collateral * fairPrice < lltv * (collateral * oraclePrice) := by
    nlinarith
  have afterDrawEquityNonpositive :
      collateral * fairPrice -
          (debt + (lltv * (collateral * oraclePrice) - debt)) ≤ 0 := by
    nlinarith
  rw [max_eq_left (sub_nonneg.mpr currentlySolvent)]
  rw [max_eq_right afterDrawEquityNonpositive]
  constructor <;> nlinarith

/-- At maximum displayed leverage, a PT position is economically insolvent
whenever recovery is below LLTV times the deterministic discount. -/
theorem pt_oracle_can_hide_redemption_insolvency
    (collateral lltv timeDiscount recovery : ℝ)
    (collateralPositive : 0 < collateral)
    (recoveryBelowLimit : recovery < lltv * timeDiscount) :
    let p : Position :=
      ⟨collateral, lltv * collateral * timeDiscount, lltv,
        ptOraclePrice timeDiscount, recovery⟩
    ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall := by
  dsimp [Position.borrowLimit, Position.oracleCollateralValue,
    Position.shortfall, Position.fairCollateralValue, ptOraclePrice]
  constructor
  · ring_nf
    exact lt_irrefl _
  · nlinarith

def FortyPercentWriteoffWitness : Prop :=
  let loss : LossState := ⟨100, 8, 40⟩
  let position : Position :=
    ⟨100, 2021 / 25, 43 / 50, 47 / 50, loss.seniorRecovery⟩
  loss.Valid ∧
    loss.seniorRecovery = 15 / 23 ∧
    position.borrowLimit = 2021 / 25 ∧
    position.fairCollateralValue = 1500 / 23 ∧
    position.shortfall = 8983 / 575 ∧
    ¬ position.borrowLimit < position.debt

/-- In normalized units, assets 100, buffer 8, and write-off 40 leave senior
recovery 15/23. At 86% LLTV and a 94-cent PT oracle, 100 PT supports debt 80.84
while realizing about 65.22, leaving about 15.62 of shortfall without violating
the displayed borrow limit. -/
theorem forty_percent_writeoff_witness : FortyPercentWriteoffWitness := by
  norm_num [FortyPercentWriteoffWitness, LossState.Valid,
    LossState.seniorRecovery, Position.borrowLimit,
    Position.oracleCollateralValue, Position.fairCollateralValue,
    Position.shortfall]

end Dovetail.Finance.EconomicRisk.Usd3PendleMorpho
