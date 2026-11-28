import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-valued abstraction of lender-side utilization manipulation in a
Fraxlend pair using Variable Rate V2. Debt is held fixed while an existing
lender removes idle assets. The withdrawal raises utilization; elapsed time at
high utilization raises the stored full-utilization rate; redeposit restores
assets without undoing that stored rate. Fraxlend's deployed integer arithmetic
and exact rate curve are checked separately by the deployment replay. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Fraxlend

def utilization (debt assets : ℝ) : ℝ := debt / assets

def assetsAfterWithdrawal (assets withdrawn : ℝ) : ℝ := assets - withdrawn

def idleCash (assets debt : ℝ) : ℝ := assets - debt

/-- Removing positive idle liquidity while debt stays fixed strictly raises
utilization. -/
theorem withdrawal_raises_utilization {debt assets withdrawn : ℝ}
    (debtPositive : 0 < debt) (withdrawnPositive : 0 < withdrawn)
    (remainingPositive : 0 < assets - withdrawn) :
    utilization debt assets < utilization debt (assetsAfterWithdrawal assets withdrawn) := by
  have assetsPositive : 0 < assets := by linarith
  unfold utilization assetsAfterWithdrawal
  apply (div_lt_div_iff₀ assetsPositive remainingPositive).2
  nlinarith

/-- Withdrawing all idle cash places a solvent pair at 100% utilization. -/
theorem all_idle_cash_reaches_full_utilization {debt assets : ℝ}
    (debtPositive : 0 < debt) (solvent : debt < assets) :
    utilization debt (assetsAfterWithdrawal assets (idleCash assets debt)) = 1 := by
  have _cashPositive : 0 < idleCash assets debt := by
    simpa [idleCash] using sub_pos.mpr solvent
  unfold utilization assetsAfterWithdrawal idleCash
  rw [sub_sub_cancel]
  exact div_self (ne_of_gt debtPositive)

/-- Abstract the relevant persistent controller variable. A high-utilization
interval replaces the old stored full-utilization rate with a higher endpoint. -/
structure CurveState where
  fullUtilizationRate : ℝ

def updateRate (s : CurveState) (increase : ℝ) : CurveState :=
  ⟨s.fullUtilizationRate + increase⟩

/-- Restoring the withdrawn assets changes liquidity but does not itself reverse
the rate endpoint calculated by the preceding interest update. -/
def redeposit (s : CurveState) (_assets withdrawn : ℝ) : CurveState × ℝ :=
  (s, withdrawn)

/-- Holds by unfolding `redeposit`, which returns the curve state unchanged. It
records the modelling choice made in the definition and is not a certified
requirement. -/
theorem redeposit_preserves_updated_rate (s : CurveState) (increase assets withdrawn : ℝ) :
    (redeposit (updateRate s increase) assets withdrawn).1.fullUtilizationRate =
      s.fullUtilizationRate + increase := by
  rfl

def intervalInterest (debt endpointRate duration : ℝ) : ℝ :=
  debt * endpointRate * duration

/-- Charging the newly calculated endpoint rate over the elapsed interval makes
the additional debt exactly proportional to the rate displacement. -/
theorem endpoint_rate_excess_identity (debt oldRate newRate duration : ℝ) :
    intervalInterest debt newRate duration - intervalInterest debt oldRate duration =
      debt * duration * (newRate - oldRate) := by
  unfold intervalInterest
  ring

theorem higher_endpoint_increases_borrower_debt {debt oldRate newRate duration : ℝ}
    (debtPositive : 0 < debt) (durationPositive : 0 < duration)
    (rateHigher : oldRate < newRate) :
    0 < intervalInterest debt newRate duration - intervalInterest debt oldRate duration := by
  rw [endpoint_rate_excess_identity]
  exact mul_pos (mul_pos debtPositive durationPositive) (sub_pos.mpr rateHigher)

def lenderGain (retainedFraction protocolFeeFraction extraInterest : ℝ) : ℝ :=
  retainedFraction * (1 - protocolFeeFraction) * extraInterest

/-- A lender retaining a positive share of the pair captures a positive portion
of the additional borrower interest when the protocol fee is below 100%. -/
theorem retained_lender_captures_extra_interest
    {retainedFraction protocolFeeFraction extraInterest : ℝ}
    (retains : 0 < retainedFraction) (feeBelowOne : protocolFeeFraction < 1)
    (extraPositive : 0 < extraInterest) :
    0 < lenderGain retainedFraction protocolFeeFraction extraInterest := by
  unfold lenderGain
  exact mul_pos (mul_pos retains (sub_pos.mpr feeBelowOne)) extraPositive

def ConcreteWithdrawalWitness : Prop :=
  let assets : ℝ := 100
  let debt : ℝ := 74
  let withdrawn : ℝ := 26
  let oldRate : ℝ := 5 / 100
  let newRate : ℝ := 50 / 100
  let duration : ℝ := 2 / 365
  idleCash assets debt = withdrawn ∧
    utilization debt assets = 37 / 50 ∧
    utilization debt (assetsAfterWithdrawal assets withdrawn) = 1 ∧
    0 < intervalInterest debt newRate duration -
      intervalInterest debt oldRate duration ∧
    intervalInterest debt newRate duration - intervalInterest debt oldRate duration = 333 / 1825

theorem concrete_withdrawal_witness : ConcreteWithdrawalWitness := by
  norm_num [ConcreteWithdrawalWitness, idleCash, utilization, assetsAfterWithdrawal,
    intervalInterest]

end Dovetail.Finance.EconomicRisk.Fraxlend
