import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Utilization-trigger model for Clearpool Dynamic pools. The warning predicate
is written without division so its domain is explicit. The model proves that a
feasible lender withdrawal can move a below-threshold pool exactly to warning. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Clearpool

def warning (threshold debt supply : ℝ) : Prop := threshold * supply ≤ debt

def liquidCash (debt supply : ℝ) : ℝ := supply - debt

def supplyAfterWithdrawal (supply withdrawn : ℝ) : ℝ := supply - withdrawn

def triggerWithdrawal (threshold debt supply : ℝ) : ℝ :=
  supply - debt / threshold

def feasibleWithdrawal (debt supply withdrawn : ℝ) : Prop :=
  0 ≤ withdrawn ∧ withdrawn ≤ liquidCash debt supply

theorem trigger_positive {threshold debt supply : ℝ}
    (thresholdPositive : 0 < threshold) (initialBelow : debt < threshold * supply) :
    0 < triggerWithdrawal threshold debt supply := by
  unfold triggerWithdrawal
  have : debt / threshold < supply :=
    (div_lt_iff₀ thresholdPositive).2 (by simpa [mul_comm] using initialBelow)
  linarith

theorem trigger_is_feasible {threshold debt supply : ℝ}
    (debtPositive : 0 < debt) (thresholdPositive : 0 < threshold)
    (thresholdAtMostOne : threshold ≤ 1)
    (initialBelow : debt < threshold * supply) :
    feasibleWithdrawal debt supply (triggerWithdrawal threshold debt supply) := by
  constructor
  · exact (trigger_positive thresholdPositive initialBelow).le
  · unfold triggerWithdrawal liquidCash
    have debtLeScaled : debt ≤ debt / threshold := by
      apply (le_div_iff₀ thresholdPositive).2
      nlinarith
    linarith

/-- The withdrawal is defined so that the post-withdrawal denominator puts the
pool exactly on the warning boundary. -/
theorem trigger_reaches_warning {threshold debt supply : ℝ}
    (thresholdPositive : 0 < threshold) :
    warning threshold debt
      (supplyAfterWithdrawal supply (triggerWithdrawal threshold debt supply)) := by
  have thresholdNonzero : threshold ≠ 0 := ne_of_gt thresholdPositive
  unfold warning supplyAfterWithdrawal triggerWithdrawal
  field_simp
  linarith

theorem remaining_cash_after_trigger {threshold debt supply : ℝ}
    (thresholdPositive : 0 < threshold) :
    liquidCash debt (supplyAfterWithdrawal supply (triggerWithdrawal threshold debt supply)) =
      debt * (1 - threshold) / threshold := by
  have thresholdNonzero : threshold ≠ 0 := ne_of_gt thresholdPositive
  unfold liquidCash supplyAfterWithdrawal triggerWithdrawal
  field_simp
  ring

/-- At 85% debt and a 99% warning threshold, 14/99 of initial claims can leave
at par and only 17/1980 of initial claims remain as cash. -/
theorem target_utilization_exact (supply : ℝ) :
    triggerWithdrawal (99 / 100) (85 / 100 * supply) supply = 14 / 99 * supply ∧
      liquidCash (85 / 100 * supply)
        (supplyAfterWithdrawal supply
          (triggerWithdrawal (99 / 100) (85 / 100 * supply) supply)) =
        17 / 1980 * supply := by
  constructor <;>
    norm_num [triggerWithdrawal, liquidCash, supplyAfterWithdrawal] <;> ring

/-- Borrower balance-sheet net worth is absent from the warning predicate. A
borrower can therefore be solvent by this external metric and still be placed
in warning by lender redemptions. -/
theorem solvent_borrower_can_be_warned (supply netWorth : ℝ)
    (supplyPositive : 0 < supply) (solvent : 85 / 100 * supply ≤ netWorth) :
    feasibleWithdrawal (85 / 100 * supply) supply (14 / 99 * supply) ∧
      warning (99 / 100) (85 / 100 * supply)
        (supplyAfterWithdrawal supply (14 / 99 * supply)) ∧
      85 / 100 * supply ≤ netWorth := by
  have debtPositive : 0 < 85 / 100 * supply := by positivity
  have thresholdPositive : (0 : ℝ) < 99 / 100 := by norm_num
  have initialBelow : 85 / 100 * supply < 99 / 100 * supply := by nlinarith
  have exact := (target_utilization_exact supply).1
  refine ⟨?_, ?_, solvent⟩
  · rw [← exact]
    exact trigger_is_feasible debtPositive thresholdPositive (by norm_num) initialBelow
  · rw [← exact]
    exact trigger_reaches_warning thresholdPositive

end Dovetail.Finance.EconomicRisk.Clearpool
