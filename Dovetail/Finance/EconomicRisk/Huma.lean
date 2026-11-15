import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-valued abstraction of loss allocation around Huma's share accounting.
The model distinguishes the underlying credit impairment from the transfer caused
when shares are redeemed at the pre-impairment price before the loss is recorded.
The deployed integer arithmetic, access controls, and live caps are checked
separately by the state replay. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Huma

/-- Loss avoided by redeeming a stale dollar claim before an impairment is
recognized. `loss / assets` is the impairment fraction. -/
def lossAvoided (stalePayout loss assets : ℝ) : ℝ :=
  stalePayout * loss / assets

/-- Aggregate value remaining holders would have after the impairment if the
early holder shared the loss pro rata. -/
def remainingValueWithoutStaleExit (assets loss stalePayout : ℝ) : ℝ :=
  (assets - stalePayout) * (assets - loss) / assets

/-- Aggregate value left for remaining holders after paying the early holder at
the stale pre-loss value. -/
def remainingValueAfterStaleExit (assets loss stalePayout : ℝ) : ℝ :=
  assets - loss - stalePayout

/-- A stale redemption does not create the underlying credit loss. It transfers
exactly the early redeemer's avoided pro-rata loss to the remaining holders. -/
theorem stale_exit_transfers_avoided_loss
    {assets loss stalePayout : ℝ} (assetsPositive : 0 < assets) :
    remainingValueWithoutStaleExit assets loss stalePayout -
        remainingValueAfterStaleExit assets loss stalePayout =
      lossAvoided stalePayout loss assets := by
  unfold remainingValueWithoutStaleExit remainingValueAfterStaleExit lossAvoided
  field_simp [ne_of_gt assetsPositive]
  ring

def exitFee (stalePayout feeFraction : ℝ) : ℝ := stalePayout * feeFraction

def netLossAvoided (stalePayout impairmentFraction feeFraction : ℝ) : ℝ :=
  stalePayout * impairmentFraction - exitFee stalePayout feeFraction

/-- Whenever the impairment fraction exceeds the exit-fee fraction, an informed
early exit has positive net value before transaction costs. -/
theorem informed_exit_is_profitable
    {stalePayout impairmentFraction feeFraction : ℝ}
    (payoutPositive : 0 < stalePayout)
    (impairmentExceedsFee : feeFraction < impairmentFraction) :
    0 < netLossAvoided stalePayout impairmentFraction feeFraction := by
  unfold netLossAvoided exitFee
  nlinarith

def LiveFivePercentWitness : Prop :=
  let stalePayout : ℝ := 4546323
  let impairmentFraction : ℝ := 5 / 100
  let feeFraction : ℝ := 3 / 10000
  lossAvoided stalePayout (impairmentFraction * 416313011) 416313011 =
      stalePayout * impairmentFraction ∧
    exitFee stalePayout feeFraction = 13638969 / 10000 ∧
    225900 < netLossAvoided stalePayout impairmentFraction feeFraction

/-- Rounded live-state witness: a $4,546,323 capped instant exit before a 5%
loss mark avoids $227,316.15 of loss, costs $1,363.8969 at 3 bps, and has more
than $225,900 of net value. -/
theorem live_five_percent_witness : LiveFivePercentWitness := by
  norm_num [LiveFivePercentWitness, lossAvoided, exitFee, netLossAvoided]

end Dovetail.Finance.EconomicRisk.Huma
