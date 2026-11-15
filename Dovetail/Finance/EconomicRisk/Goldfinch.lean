import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Net-asset-value timing model for Goldfinch Senior Pool epochs. It compares
the observed checkpoint-before-writedown ordering with loss-first pricing.
Balances are exact reals; token-unit rounding and fees are outside the model. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Goldfinch

structure Epoch where
  totalShares : ℝ
  queuedShares : ℝ
  sharePrice : ℝ
  pendingLoss : ℝ
  availableCash : ℝ

def Epoch.Valid (s : Epoch) : Prop :=
  0 < s.totalShares ∧
    0 < s.queuedShares ∧ s.queuedShares < s.totalShares ∧
    0 < s.pendingLoss ∧
    s.pendingLoss ≤ s.sharePrice * s.totalShares ∧
    s.queuedShares * s.sharePrice ≤ s.availableCash

def Epoch.stalePayout (s : Epoch) : ℝ := s.queuedShares * s.sharePrice

def Epoch.lossFirstPrice (s : Epoch) : ℝ :=
  s.sharePrice - s.pendingLoss / s.totalShares

def Epoch.lossFirstPayout (s : Epoch) : ℝ :=
  s.queuedShares * s.lossFirstPrice

def Epoch.checkpointFirstRemainingPrice (s : Epoch) : ℝ :=
  s.sharePrice - s.pendingLoss / (s.totalShares - s.queuedShares)

def Epoch.exitTransfer (s : Epoch) : ℝ :=
  s.stalePayout - s.lossFirstPayout

def Epoch.lossFirstRemainingValue (s : Epoch) : ℝ :=
  (s.totalShares - s.queuedShares) * s.lossFirstPrice

def Epoch.checkpointFirstRemainingValue (s : Epoch) : ℝ :=
  (s.totalShares - s.queuedShares) * s.checkpointFirstRemainingPrice

theorem exit_transfer_eq (s : Epoch) (totalPositive : 0 < s.totalShares) :
    s.exitTransfer = s.queuedShares * s.pendingLoss / s.totalShares := by
  have totalNonzero : s.totalShares ≠ 0 := ne_of_gt totalPositive
  unfold Epoch.exitTransfer Epoch.stalePayout Epoch.lossFirstPayout Epoch.lossFirstPrice
  field_simp
  ring

/-- When a positive queued cohort exits before a positive loss is recognized,
its avoided loss is strictly positive. -/
theorem exiting_cohort_avoids_loss (s : Epoch) (valid : s.Valid) :
    0 < s.exitTransfer := by
  rw [exit_transfer_eq s valid.1]
  exact div_pos (mul_pos valid.2.1 valid.2.2.2.1) valid.1

/-- The residual cohort loses exactly the amount avoided by exiting shares. -/
theorem residual_holders_absorb_transfer (s : Epoch) (valid : s.Valid) :
    s.lossFirstRemainingValue - s.checkpointFirstRemainingValue = s.exitTransfer := by
  have totalNonzero : s.totalShares ≠ 0 := ne_of_gt valid.1
  have remainingPositive : 0 < s.totalShares - s.queuedShares := sub_pos.mpr valid.2.2.1
  have remainingNonzero : s.totalShares - s.queuedShares ≠ 0 := ne_of_gt remainingPositive
  unfold Epoch.lossFirstRemainingValue Epoch.checkpointFirstRemainingValue
    Epoch.lossFirstPrice Epoch.checkpointFirstRemainingPrice
  rw [exit_transfer_eq s valid.1]
  field_simp
  ring

theorem remaining_price_strictly_lower (s : Epoch) (valid : s.Valid) :
    s.checkpointFirstRemainingPrice < s.lossFirstPrice := by
  have totalPositive := valid.1
  have queuePositive := valid.2.1
  have queueBelow := valid.2.2.1
  have lossPositive := valid.2.2.2.1
  have remainingPositive : 0 < s.totalShares - s.queuedShares := sub_pos.mpr queueBelow
  unfold Epoch.checkpointFirstRemainingPrice Epoch.lossFirstPrice
  have reciprocal : s.pendingLoss / s.totalShares <
      s.pendingLoss / (s.totalShares - s.queuedShares) := by
    exact div_lt_div_of_pos_left lossPositive remainingPositive (by linarith)
  linarith

/-- No cash means no epoch allocation in the simplified full-or-zero checkpoint
gate. This captures why the sampled deployment did not expose an immediate exit. -/
def Epoch.checkpointedPayout (s : Epoch) : ℝ :=
  if s.stalePayout ≤ s.availableCash then s.stalePayout else 0

theorem zero_cash_blocks_positive_queue (s : Epoch)
    (queuePositive : 0 < s.queuedShares) (pricePositive : 0 < s.sharePrice)
    (noCash : s.availableCash = 0) : s.checkpointedPayout = 0 := by
  unfold Epoch.checkpointedPayout
  rw [if_neg]
  rw [noCash]
  exact not_le_of_gt (mul_pos queuePositive pricePositive)

def ConcreteEpochWitness : Prop :=
    let s : Epoch := ⟨100, 20, 1, 10, 20⟩
    s.Valid ∧ s.stalePayout = 20 ∧ s.lossFirstPayout = 18 ∧
      s.exitTransfer = 2 ∧ s.lossFirstPrice = 9 / 10 ∧
      s.checkpointFirstRemainingPrice = 7 / 8

theorem concrete_epoch_witness : ConcreteEpochWitness := by
  norm_num [ConcreteEpochWitness, Epoch.Valid, Epoch.stalePayout, Epoch.lossFirstPayout,
    Epoch.exitTransfer, Epoch.lossFirstPrice, Epoch.checkpointFirstRemainingPrice]

end Dovetail.Finance.EconomicRisk.Goldfinch
