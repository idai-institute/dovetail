import Dovetail.Prelude

/-! Bootstrap-threshold model for StableBase. It proves a persistence result
for repayment-only debt paths and separately proves the under-peg repayment
incentive. It does not assume that new borrowing is impossible. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.StableBase

def redemptionEnabled (threshold debt : ℝ) : Prop := threshold < debt

def debtAfterRepay (debt repaid : ℝ) : ℝ := debt - repaid

def repaymentBenefit (marketPrice repaid : ℝ) : ℝ :=
  repaid - marketPrice * repaid

theorem underpeg_repayment_profitable {marketPrice repaid : ℝ}
    (underPeg : marketPrice < 1) (positive : 0 < repaid) :
    0 < repaymentBenefit marketPrice repaid := by
  unfold repaymentBenefit
  nlinarith [mul_pos (sub_pos.mpr underPeg) positive]

theorem repayment_cannot_enable {threshold debt repaid : ℝ}
    (below : debt ≤ threshold) (nonnegative : 0 ≤ repaid) :
    ¬ redemptionEnabled threshold (debtAfterRepay debt repaid) := by
  unfold redemptionEnabled debtAfterRepay
  linarith

/-- Any path containing debt contraction only remains below the activation
threshold. `finalDebt ≤ initialDebt` is the exact environmental boundary. -/
theorem repayment_only_path_stays_bootstrap {threshold initialDebt finalDebt : ℝ}
    (initialBelow : initialDebt ≤ threshold) (repaymentOnly : finalDebt ≤ initialDebt) :
    ¬ redemptionEnabled threshold finalDebt := by
  unfold redemptionEnabled
  linarith

/-- An under-peg repayment can be privately profitable while moving the system
strictly farther from the redemption threshold. -/
theorem incentive_moves_away_from_threshold {threshold debt marketPrice repaid : ℝ}
    (below : debt ≤ threshold)
    (underPeg : marketPrice < 1) (positive : 0 < repaid) (withinDebt : repaid ≤ debt) :
    0 < repaymentBenefit marketPrice repaid ∧
      debtAfterRepay debt repaid < debt ∧
      0 ≤ debtAfterRepay debt repaid ∧
      ¬ redemptionEnabled threshold (debtAfterRepay debt repaid) := by
  exact ⟨underpeg_repayment_profitable underPeg positive, by simp [debtAfterRepay, positive],
    by simp [debtAfterRepay, withinDebt], repayment_cannot_enable below positive.le⟩

def ConcreteBootstrapWitness : Prop :=
    let threshold : ℝ := 5000000
    let debt : ℝ := 4900000
    let price : ℝ := 9 / 10
    let repaid : ℝ := 100000
    ¬ redemptionEnabled threshold debt ∧
      repaymentBenefit price repaid = 10000 ∧
      debtAfterRepay debt repaid = 4800000 ∧
      ¬ redemptionEnabled threshold (debtAfterRepay debt repaid)

theorem concrete_bootstrap_witness : ConcreteBootstrapWitness := by
  norm_num [ConcreteBootstrapWitness, redemptionEnabled, repaymentBenefit, debtAfterRepay]

end Dovetail.Finance.EconomicRisk.StableBase
