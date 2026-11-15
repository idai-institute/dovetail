import Dovetail.Finance.EconomicRisk.Huma

/-! The stale-price loss-allocation model applies to Midas instant redemption as
well as Huma. This module records the concrete mF-ONE fork witness separately;
the deployed access checks, liquidity route, and integer execution are evidenced
by the fork replay outside this real-valued model. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.Midas

open Dovetail.Finance.EconomicRisk.Huma

def MFOneForkWitness : Prop :=
  let stalePositionValue : ℝ := 450847012 / 1000
  let impairmentFraction : ℝ := 5 / 100
  let feeFraction : ℝ := 1 / 100
  stalePositionValue * (1 - feeFraction) = 44633854188 / 100000 ∧
    exitFee stalePositionValue feeFraction = 112711753 / 25000 ∧
    18033 < netLossAvoided stalePositionValue impairmentFraction feeFraction

/-- The 400,000-share fork redemption paid $446,338.54188 after its 1% fee.
At a hidden 5% impairment, stale redemption has more than $18,033 of net value
relative to retaining the position through the mark. -/
theorem mfOne_fork_five_percent_witness : MFOneForkWitness := by
  norm_num [MFOneForkWitness, exitFee, netLossAvoided]

end Dovetail.Finance.EconomicRisk.Midas
