import Dovetail.Prelude
import Mathlib.Tactic.Ring

/-! Two-bridge reserve model for a fungible receipt token. A depositor can mint
against an impaired asset and burn the common receipt against a healthy reserve.
The atomic path leaves receipt supply unchanged while lowering reserve value. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.JuiceDollar

structure Reserves where
  healthy : ℝ
  impaired : ℝ
  claims : ℝ

def Reserves.marketValue (impairedPrice : ℝ) (s : Reserves) : ℝ :=
  s.healthy + impairedPrice * s.impaired

/-- Net effect of deposit/mint at the impaired bridge followed by burn/withdraw
at the healthy bridge. Mint and burn cancel, so common-token claims do not move. -/
def Reserves.crossRedeem (s : Reserves) (q : ℝ) : Reserves :=
  ⟨s.healthy - q, s.impaired + q, s.claims⟩

def feasible (healthyReserve healthyMinted impairedMintHeadroom q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ healthyReserve ∧ q ≤ healthyMinted ∧ q ≤ impairedMintHeadroom

def arbitrageProfit (impairedPrice q : ℝ) : ℝ :=
  (1 - impairedPrice) * q

theorem depeg_arbitrage_positive {impairedPrice q : ℝ}
    (depegged : impairedPrice < 1)
    (positive : 0 < q) : 0 < arbitrageProfit impairedPrice q := by
  exact mul_pos (sub_pos.mpr depegged) positive

/-- The arbitrageur's gross profit is exactly the common reserve basket's loss
in market value, before fees and execution costs. -/
theorem reserve_loss_equals_profit (s : Reserves) (impairedPrice q : ℝ) :
    s.marketValue impairedPrice - (s.crossRedeem q).marketValue impairedPrice =
      arbitrageProfit impairedPrice q := by
  unfold Reserves.marketValue Reserves.crossRedeem arbitrageProfit
  ring

theorem claims_unchanged (s : Reserves) (q : ℝ) :
    (s.crossRedeem q).claims = s.claims := rfl

/-- Sufficient impaired-bridge headroom lets the first mover remove the entire
healthy reserve. This is a cohort-allocation witness, not an inevitability claim. -/
theorem first_mover_can_drain_healthy (s : Reserves) (healthyMinted headroom : ℝ)
    (healthyNonnegative : 0 ≤ s.healthy) (mintedEnough : s.healthy ≤ healthyMinted)
    (headroomEnough : s.healthy ≤ headroom) :
    feasible s.healthy healthyMinted headroom s.healthy ∧
      (s.crossRedeem s.healthy).healthy = 0 := by
  exact ⟨⟨healthyNonnegative, le_rfl, mintedEnough, headroomEnough⟩,
    by simp [Reserves.crossRedeem]⟩

def ConcreteCrossBridgeWitness : Prop :=
    let before : Reserves := ⟨100, 0, 100⟩
    let after := before.crossRedeem 100
    feasible before.healthy 100 100 100 ∧
      after.healthy = 0 ∧ after.impaired = 100 ∧ after.claims = 100 ∧
      before.marketValue (1 / 2) - after.marketValue (1 / 2) = 50 ∧
      arbitrageProfit (1 / 2) 100 = 50

theorem concrete_cross_bridge_witness : ConcreteCrossBridgeWitness := by
  norm_num [ConcreteCrossBridgeWitness, feasible, Reserves.crossRedeem,
    Reserves.marketValue, arbitrageProfit]

end Dovetail.Finance.EconomicRisk.JuiceDollar
