import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-valued abstraction of Vesu V2's adaptive interest-rate controller.
An existing lender can remove idle reserves while nominal debt is unchanged.
Utilization above the controller's upper band increases the stored rate at full
utilization. Re-depositing the reserves can return utilization to the controller
deadband, where the elevated endpoint is preserved. Integer rounding and the
deployed market witness are checked separately by the state replay. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Vesu

def utilization (debt reserve : ℝ) : ℝ := debt / (debt + reserve)

def reserveAfterWithdrawal (reserve withdrawn : ℝ) : ℝ := reserve - withdrawn

/-- With positive debt and positive remaining reserves, removing reserves
strictly raises utilization. -/
theorem withdrawal_raises_utilization {debt reserve withdrawn : ℝ}
    (debtPositive : 0 < debt) (withdrawnPositive : 0 < withdrawn)
    (remainingReservePositive : 0 < reserve - withdrawn) :
    utilization debt reserve < utilization debt (reserveAfterWithdrawal reserve withdrawn) := by
  have totalPositive : 0 < debt + reserve := by linarith
  have remainingTotalPositive : 0 < debt + (reserve - withdrawn) := by linarith
  unfold utilization reserveAfterWithdrawal
  apply (div_lt_div_iff₀ totalPositive remainingTotalPositive).2
  nlinarith

/-- The high-utilization branch of Vesu's full-rate controller, before caps. -/
def growthUpdate (fullRate halfLife utilizationDelta duration : ℝ) : ℝ :=
  fullRate * (halfLife + utilizationDelta * duration) / halfLife

/-- Positive time above the upper utilization band strictly raises a positive
full-utilization rate. -/
theorem high_utilization_raises_full_rate
    {fullRate halfLife utilizationDelta duration : ℝ}
    (fullPositive : 0 < fullRate) (halfPositive : 0 < halfLife)
    (deltaPositive : 0 < utilizationDelta) (durationPositive : 0 < duration) :
    fullRate < growthUpdate fullRate halfLife utilizationDelta duration := by
  unfold growthUpdate
  rw [lt_div_iff₀ halfPositive]
  nlinarith [mul_pos deltaPositive durationPositive]

/-- Inside Vesu's utilization deadband, the controller leaves its stored
full-utilization rate unchanged. -/
def deadbandUpdate (fullRate : ℝ) : ℝ := fullRate

theorem deadband_preserves_elevated_rate
    (fullRate halfLife utilizationDelta duration : ℝ) :
    deadbandUpdate (growthUpdate fullRate halfLife utilizationDelta duration) =
      growthUpdate fullRate halfLife utilizationDelta duration := by
  rfl

/-- Linear interpolation on the above-target section of the rate curve. -/
def rateAboveTarget
    (zeroRate targetPercent targetUtilization currentUtilization fullRate : ℝ) : ℝ :=
  let targetRate := zeroRate + (fullRate - zeroRate) * targetPercent
  targetRate +
    (currentUtilization - targetUtilization) * (fullRate - targetRate) /
      (1 - targetUtilization)

/-- At fixed utilization above target and below 100%, raising the full-rate
endpoint strictly raises the borrower rate when the target-rate percentage is
strictly between zero and one. -/
theorem higher_full_rate_raises_borrow_rate
    {zeroRate targetPercent targetUtilization currentUtilization oldFull newFull : ℝ}
    (targetPercentPositive : 0 < targetPercent)
    (targetPercentBelowOne : targetPercent < 1)
    (aboveTarget : targetUtilization < currentUtilization)
    (belowFull : currentUtilization < 1)
    (fullHigher : oldFull < newFull) :
    rateAboveTarget zeroRate targetPercent targetUtilization currentUtilization oldFull <
      rateAboveTarget zeroRate targetPercent targetUtilization currentUtilization newFull := by
  have denominatorPositive : 0 < 1 - targetUtilization := by linarith
  have differenceIdentity :
      rateAboveTarget zeroRate targetPercent targetUtilization currentUtilization newFull -
          rateAboveTarget zeroRate targetPercent targetUtilization currentUtilization oldFull =
        (newFull - oldFull) *
          (targetPercent +
            (currentUtilization - targetUtilization) * (1 - targetPercent) /
              (1 - targetUtilization)) := by
    dsimp [rateAboveTarget]
    field_simp [ne_of_gt denominatorPositive]
    ring
  rw [← sub_pos, differenceIdentity]
  apply mul_pos (sub_pos.mpr fullHigher)
  exact add_pos targetPercentPositive
    (div_pos (mul_pos (sub_pos.mpr aboveTarget) (sub_pos.mpr targetPercentBelowOne))
      denominatorPositive)

def FourDayControllerWitness : Prop :=
  let oldFull : ℝ := 1
  let halfLife : ℝ := 5
  let utilizationDelta : ℝ := 7 / 8
  let duration : ℝ := 4
  growthUpdate oldFull halfLife utilizationDelta duration = 17 / 10 ∧
    deadbandUpdate (growthUpdate oldFull halfLife utilizationDelta duration) = 17 / 10

/-- At 99% utilization against a 92% upper band, the normalized utilization
deviation is 7/8. Four days against a five-day half-life multiplies the stored
full-rate endpoint by 1.7, before the configured cap. -/
theorem four_day_controller_witness : FourDayControllerWitness := by
  norm_num [FourDayControllerWitness, growthUpdate, deadbandUpdate]

end Dovetail.Finance.EconomicRisk.Vesu
