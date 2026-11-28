import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-valued model of the deployed Maple syrupUSDC / Morpho oracle
composition. Maple maintains a gross deposit conversion and a net exit
conversion that deducts unrealized losses. Morpho's ERC-4626 vault adapter uses
the gross conversion. Integer rounding, stablecoin prices, recovery timing,
liquidation execution, and deployment correspondence are checked separately. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.MapleMorpho

structure State where
  grossAssets : ℝ
  unrealizedLosses : ℝ
  totalShares : ℝ
  collateralShares : ℝ
  lltv : ℝ

def State.Valid (s : State) : Prop :=
  0 < s.grossAssets ∧
    0 < s.unrealizedLosses ∧ s.unrealizedLosses < s.grossAssets ∧
    0 < s.totalShares ∧
    0 < s.collateralShares ∧
    0 < s.lltv ∧ s.lltv < 1

/-- Maple's ERC-4626 deposit conversion used by the deployed Morpho oracle. -/
def State.oraclePrice (s : State) : ℝ := s.grossAssets / s.totalShares

/-- Maple's redemption conversion while an impairment is outstanding. -/
def State.exitPrice (s : State) : ℝ :=
  (s.grossAssets - s.unrealizedLosses) / s.totalShares

def State.oracleCollateralValue (s : State) : ℝ :=
  s.collateralShares * s.oraclePrice

def State.exitCollateralValue (s : State) : ℝ :=
  s.collateralShares * s.exitPrice

def State.borrowLimit (s : State) : ℝ :=
  s.lltv * s.oracleCollateralValue

/-- Shortfall if a position borrows to Morpho's displayed limit and the
collateral can realize only Maple's exit value. -/
def State.maxLeveredShortfall (s : State) : ℝ :=
  s.borrowLimit - s.exitCollateralValue

/-- Profit before execution costs for a participant that buys impaired shares
at exit value, posts them at Morpho's gross oracle value, borrows to the limit,
and does not repay. This is the same cash-flow expression as lender shortfall. -/
def State.discountAcquisitionProfit (s : State) : ℝ :=
  s.borrowLimit - s.exitCollateralValue

theorem price_gap_eq (s : State) (sharesPositive : 0 < s.totalShares) :
    s.oraclePrice - s.exitPrice = s.unrealizedLosses / s.totalShares := by
  have sharesNonzero : s.totalShares ≠ 0 := ne_of_gt sharesPositive
  unfold State.oraclePrice State.exitPrice
  field_simp [sharesNonzero]
  ring

theorem collateral_gap_eq (s : State) (sharesPositive : 0 < s.totalShares) :
    s.oracleCollateralValue - s.exitCollateralValue =
      s.collateralShares * s.unrealizedLosses / s.totalShares := by
  have sharesNonzero : s.totalShares ≠ 0 := ne_of_gt sharesPositive
  unfold State.oracleCollateralValue State.exitCollateralValue
    State.oraclePrice State.exitPrice
  field_simp [sharesNonzero]
  ring

theorem max_levered_shortfall_eq (s : State) (sharesPositive : 0 < s.totalShares) :
    s.maxLeveredShortfall =
      s.collateralShares *
        (s.unrealizedLosses - (1 - s.lltv) * s.grossAssets) / s.totalShares := by
  have sharesNonzero : s.totalShares ≠ 0 := ne_of_gt sharesPositive
  unfold State.maxLeveredShortfall State.borrowLimit State.oracleCollateralValue
    State.exitCollateralValue State.oraclePrice State.exitPrice
  field_simp [sharesNonzero]
  ring

/-- Once Maple's impairment fraction exceeds Morpho's equity buffer `1-LLTV`,
a position at the displayed borrow limit is worth less on exit than its debt. -/
theorem impairment_exceeding_equity_buffer_creates_shortfall
    (s : State) (valid : s.Valid)
    (threshold : (1 - s.lltv) * s.grossAssets < s.unrealizedLosses) :
    0 < s.maxLeveredShortfall := by
  rw [max_levered_shortfall_eq s valid.2.2.2.1]
  exact div_pos
    (mul_pos valid.2.2.2.2.1 (sub_pos.mpr threshold))
    valid.2.2.2.1

/-- Once impairment exceeds the equity buffer, Maple exit value of the
collateral is below the oracle borrow limit. -/
theorem exit_value_below_borrow_limit
    (s : State) (valid : s.Valid)
    (threshold : (1 - s.lltv) * s.grossAssets < s.unrealizedLosses) :
    s.exitCollateralValue < s.borrowLimit := by
  have positive := impairment_exceeding_equity_buffer_creates_shortfall s valid threshold
  unfold State.maxLeveredShortfall at positive
  linarith

/-- Some debt level that Morpho's oracle predicate accepts, `debt ≤ borrowLimit`,
exceeds Maple exit value of the collateral. The debt is quantified, so the
oracle-side condition is a constraint on it and not a reflexive comparison. -/
theorem oracle_accepts_exit_insolvent_debt
    (s : State) (valid : s.Valid)
    (threshold : (1 - s.lltv) * s.grossAssets < s.unrealizedLosses) :
    ∃ debt : ℝ, debt ≤ s.borrowLimit ∧ s.exitCollateralValue < debt :=
  ⟨s.borrowLimit, le_rfl, exit_value_below_borrow_limit s valid threshold⟩

/-- Earlier form of `oracle_accepts_exit_insolvent_debt` with the debt fixed at
the borrow limit. Its first conjunct is irreflexivity of `<` and carries no
content; the second is `exit_value_below_borrow_limit`. -/
theorem oracle_can_hide_exit_insolvency
    (s : State) (valid : s.Valid)
    (threshold : (1 - s.lltv) * s.grossAssets < s.unrealizedLosses) :
    ¬ s.borrowLimit < s.borrowLimit ∧
      s.exitCollateralValue < s.borrowLimit := by
  constructor
  · exact lt_irrefl _
  · have positive := impairment_exceeding_equity_buffer_creates_shortfall s valid threshold
    unfold State.maxLeveredShortfall at positive
    linarith

/-- Holds by unfolding `State.discountAcquisitionProfit`, which is defined as the
shortfall. It records the modelling choice made in the definition and is not a
certified requirement. -/
theorem acquisition_profit_equals_lender_shortfall (s : State) :
    s.discountAcquisitionProfit = s.maxLeveredShortfall := by
  rfl

theorem discounted_acquisition_is_profitable
    (s : State) (valid : s.Valid)
    (threshold : (1 - s.lltv) * s.grossAssets < s.unrealizedLosses) :
    0 < s.discountAcquisitionProfit := by
  rw [acquisition_profit_equals_lender_shortfall]
  exact impairment_exceeding_equity_buffer_creates_shortfall s valid threshold

def TwentyPercentWitness : Prop :=
  let s : State := ⟨100, 20, 100, 100, 915 / 1000⟩
  s.Valid ∧
    s.oraclePrice = 1 ∧
    s.exitPrice = 4 / 5 ∧
    s.borrowLimit = 183 / 2 ∧
    s.exitCollateralValue = 80 ∧
    s.maxLeveredShortfall = 23 / 2 ∧
    s.discountAcquisitionProfit = 23 / 2

/-- With a 20% exit haircut and 91.5% LLTV, 100 gross units of collateral can
support 91.5 units of debt despite realizing only 80, leaving 11.5 shortfall. -/
theorem twenty_percent_witness : TwentyPercentWitness := by
  norm_num [TwentyPercentWitness, State.Valid, State.oraclePrice, State.exitPrice,
    State.borrowLimit, State.oracleCollateralValue, State.exitCollateralValue,
    State.maxLeveredShortfall, State.discountAcquisitionProfit]

end Dovetail.Finance.EconomicRisk.MapleMorpho
