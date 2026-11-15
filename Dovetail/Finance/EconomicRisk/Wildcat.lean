import Dovetail.Prelude
import Mathlib.Tactic.Ring

/-! Reserve and penalty model for Wildcat V2. A funded withdrawal becomes a
100%-reserved unclaimed liability while the remaining supply still requires its
reserve ratio. The proofs isolate the resulting shortfall and conditional fee. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Wildcat

def initialAssets (reserveRatio supply : ℝ) : ℝ := reserveRatio * supply

def postWithdrawalRequired (reserveRatio supply withdrawn : ℝ) : ℝ :=
  withdrawn + reserveRatio * (supply - withdrawn)

def reserveShortfall (reserveRatio supply withdrawn : ℝ) : ℝ :=
  postWithdrawalRequired reserveRatio supply withdrawn - initialAssets reserveRatio supply

def delinquent (assets required : ℝ) : Prop := assets < required

def fundedAtMinimum (reserveRatio supply withdrawn : ℝ) : Prop :=
  0 ≤ reserveRatio ∧ reserveRatio < 1 ∧ 0 < withdrawn ∧
    withdrawn ≤ initialAssets reserveRatio supply ∧ withdrawn ≤ supply

theorem shortfall_eq (reserveRatio supply withdrawn : ℝ) :
    reserveShortfall reserveRatio supply withdrawn = (1 - reserveRatio) * withdrawn := by
  unfold reserveShortfall postWithdrawalRequired initialAssets
  ring

/-- At the exact reserve requirement, every positive funded withdrawal causes
delinquency when the reserve ratio is below 100%. -/
theorem positive_withdrawal_causes_delinquency {reserveRatio supply withdrawn : ℝ}
    (funded : fundedAtMinimum reserveRatio supply withdrawn) :
    delinquent (initialAssets reserveRatio supply)
      (postWithdrawalRequired reserveRatio supply withdrawn) := by
  unfold delinquent
  rw [show postWithdrawalRequired reserveRatio supply withdrawn =
      initialAssets reserveRatio supply + reserveShortfall reserveRatio supply withdrawn by
    unfold reserveShortfall; ring]
  rw [shortfall_eq]
  have : 0 < (1 - reserveRatio) * withdrawn :=
    mul_pos (sub_pos.mpr funded.2.1) funded.2.2.1
  linarith

def cureAmount (reserveRatio withdrawn : ℝ) : ℝ :=
  (1 - reserveRatio) * withdrawn

theorem cure_exact (reserveRatio supply withdrawn : ℝ) :
    initialAssets reserveRatio supply + cureAmount reserveRatio withdrawn =
      postWithdrawalRequired reserveRatio supply withdrawn := by
  unfold initialAssets cureAmount postWithdrawalRequired
  ring

def penaltyGain (penaltyRate duration retainedBalance : ℝ) : ℝ :=
  penaltyRate * duration * retainedBalance

/-- If the borrower remains delinquent through the relevant penalty interval,
a lender retaining a positive balance receives positive additional interest. -/
theorem retained_balance_earns_penalty {penaltyRate duration retainedBalance : ℝ}
    (ratePositive : 0 < penaltyRate) (durationPositive : 0 < duration)
    (balancePositive : 0 < retainedBalance) :
    0 < penaltyGain penaltyRate duration retainedBalance := by
  unfold penaltyGain
  positivity

/-- The cure obligation scales with the small trigger, while the lender's
conditional fee scales with an independently larger retained balance. -/
theorem trigger_benefit_scaling (penaltyRate duration multiplier withdrawn : ℝ) :
    penaltyGain penaltyRate duration (multiplier * withdrawn) =
      multiplier * (penaltyRate * duration * withdrawn) := by
  unfold penaltyGain
  ring

def ConcreteWithdrawalWitness : Prop :=
    let ratio : ℝ := 1 / 5
    let supply : ℝ := 100
    let withdrawn : ℝ := 1
    let retained : ℝ := 49
    initialAssets ratio supply = 20 ∧
      fundedAtMinimum ratio supply withdrawn ∧
      postWithdrawalRequired ratio supply withdrawn = 104 / 5 ∧
      reserveShortfall ratio supply withdrawn = 4 / 5 ∧
      delinquent (initialAssets ratio supply)
        (postWithdrawalRequired ratio supply withdrawn) ∧
      cureAmount ratio withdrawn = 4 / 5 ∧
      penaltyGain (1 / 10) 1 retained = 49 / 10

theorem concrete_withdrawal_witness : ConcreteWithdrawalWitness := by
  norm_num [ConcreteWithdrawalWitness, fundedAtMinimum, initialAssets,
    postWithdrawalRequired, reserveShortfall, delinquent, cureAmount, penaltyGain]

end Dovetail.Finance.EconomicRisk.Wildcat
