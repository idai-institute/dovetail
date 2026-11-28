import Dovetail.Prelude
import Mathlib.Tactic.Ring

/-! A real-valued model of the deployed Spiko EUTBL and eurSAFO / EURCV Morpho
markets. Both tokens publish a daily NAV and restrict transfers to approved
endpoints. Morpho values collateral with the last stored NAV and applies a
96.5% LLTV to EUTBL and 94.5% LLTV to eurSAFO.
The model separates price/recovery shortfall from transfer reachability; it
does not assert that EUTBL is currently impaired or paused. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.EutblMorpho

/-- Between reports, changing economic recovery does not change the stored NAV. -/
def storedNavAtRecovery (storedNav _recovery : ℝ) : ℝ := storedNav

/-- Holds by unfolding `storedNavAtRecovery`, which does not read that argument. It records
the modelling choice made in the definition and is not a certified requirement. -/
theorem stored_nav_is_recovery_invariant
    (storedNav firstRecovery secondRecovery : ℝ) :
    storedNavAtRecovery storedNav firstRecovery =
      storedNavAtRecovery storedNav secondRecovery := by
  rfl

structure Position where
  markedCollateral : ℝ
  debt : ℝ
  lltv : ℝ
  recovery : ℝ

def Position.borrowLimit (p : Position) : ℝ :=
  p.lltv * p.markedCollateral

def Position.recoverableCollateral (p : Position) : ℝ :=
  p.recovery * p.markedCollateral

def Position.shortfall (p : Position) : ℝ :=
  p.debt - p.recoverableCollateral

def Position.atLimit (collateral lltv recovery : ℝ) : Position :=
  ⟨collateral, lltv * collateral, lltv, recovery⟩

def Position.borrowerCapitalAtLimit (p : Position) : ℝ :=
  p.markedCollateral - p.borrowLimit

/-- A maximally levered position is still oracle-healthy while recovery below
LLTV creates positive lender shortfall. -/
theorem recovery_below_lltv_creates_hidden_shortfall
    (collateral lltv recovery : ℝ)
    (collateralPositive : 0 < collateral)
    (recoveryBelowLimit : recovery < lltv) :
    let p := Position.atLimit collateral lltv recovery
    ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall := by
  dsimp [Position.atLimit, Position.borrowLimit, Position.shortfall,
    Position.recoverableCollateral]
  constructor
  · exact lt_irrefl _
  · nlinarith

/-- For any nonnegative position within the displayed limit, recovery at least
as high as LLTV prevents principal shortfall. -/
theorem lltv_buffer_prevents_shortfall
    (p : Position)
    (collateralNonnegative : 0 ≤ p.markedCollateral)
    (withinLimit : p.debt ≤ p.borrowLimit)
    (recoveryAtLeastLimit : p.lltv ≤ p.recovery) :
    p.shortfall ≤ 0 := by
  unfold Position.shortfall Position.recoverableCollateral
    Position.borrowLimit at *
  have scaled := mul_le_mul_of_nonneg_right recoveryAtLeastLimit collateralNonnegative
  linarith

/-- At 96.5% LLTV, recovery below 79% makes lender shortfall more than five
times the borrower's remaining capital after drawing to the limit. -/
theorem five_to_one_loss_boundary
    (collateral recovery : ℝ)
    (collateralPositive : 0 < collateral)
    (recoveryBelowSeventyNinePercent : recovery < 79 / 100) :
    let p := Position.atLimit collateral (965 / 1000) recovery
    5 * p.borrowerCapitalAtLimit < p.shortfall := by
  dsimp [Position.atLimit, Position.borrowerCapitalAtLimit,
    Position.borrowLimit, Position.shortfall, Position.recoverableCollateral]
  norm_num at recoveryBelowSeventyNinePercent ⊢
  nlinarith

/-- At 94.5% LLTV, recovery below 67% makes lender shortfall more than five
times the borrower's remaining capital after drawing to the limit. -/
theorem eurSafo_five_to_one_loss_boundary
    (collateral recovery : ℝ)
    (collateralPositive : 0 < collateral)
    (recoveryBelowSixtySevenPercent : recovery < 67 / 100) :
    let p := Position.atLimit collateral (945 / 1000) recovery
    5 * p.borrowerCapitalAtLimit < p.shortfall := by
  dsimp [Position.atLimit, Position.borrowerCapitalAtLimit,
    Position.borrowLimit, Position.shortfall, Position.recoverableCollateral]
  norm_num at recoveryBelowSixtySevenPercent ⊢
  nlinarith

/-- Transfer-gated collateral can be seized only while the token is unpaused
and both the protocol sender and liquidation receiver are approved. -/
def seizureReachable (unpaused senderApproved receiverApproved : Bool) : Bool :=
  unpaused && senderApproved && receiverApproved

theorem paused_token_blocks_seizure
    (senderApproved receiverApproved : Bool) :
    seizureReachable false senderApproved receiverApproved = false := by
  simp [seizureReachable]

theorem unapproved_receiver_blocks_seizure
    (unpaused senderApproved : Bool) :
    seizureReachable unpaused senderApproved false = false := by
  simp [seizureReachable]

def TwentyFivePercentImpairmentWitness : Prop :=
  let p := Position.atLimit 100 (965 / 1000) (3 / 4)
  p.borrowLimit = 193 / 2 ∧
    p.recoverableCollateral = 75 ∧
    p.shortfall = 43 / 2 ∧
    p.borrowerCapitalAtLimit = 7 / 2 ∧
    6 * p.borrowerCapitalAtLimit < p.shortfall

/-- With 100 marked units, 96.5 debt, and 75 recovery, lender shortfall is
21.5 while borrower capital at the limit is 3.5; shortfall exceeds 6× capital. -/
theorem twenty_five_percent_impairment_witness :
    TwentyFivePercentImpairmentWitness := by
  norm_num [TwentyFivePercentImpairmentWitness, Position.atLimit,
    Position.borrowLimit, Position.recoverableCollateral, Position.shortfall,
    Position.borrowerCapitalAtLimit]

def EurSafoFiftyPercentImpairmentWitness : Prop :=
  let p := Position.atLimit 100 (945 / 1000) (1 / 2)
  p.borrowLimit = 189 / 2 ∧
    p.recoverableCollateral = 50 ∧
    p.shortfall = 89 / 2 ∧
    p.borrowerCapitalAtLimit = 11 / 2 ∧
    8 * p.borrowerCapitalAtLimit < p.shortfall

/-- With 100 marked units, 94.5 debt, and 50 recovery, lender shortfall is
44.5 while borrower capital at the limit is 5.5; shortfall exceeds 8× capital. -/
theorem eurSafo_fifty_percent_impairment_witness :
    EurSafoFiftyPercentImpairmentWitness := by
  norm_num [EurSafoFiftyPercentImpairmentWitness, Position.atLimit,
    Position.borrowLimit, Position.recoverableCollateral, Position.shortfall,
    Position.borrowerCapitalAtLimit]

end Dovetail.Finance.EconomicRisk.EutblMorpho
