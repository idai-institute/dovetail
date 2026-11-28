import Dovetail.Prelude
import Mathlib.Tactic.Ring

/-! A real-valued model of the Vesper USD / sUSDv / Morpho composition.
The lending oracle follows reported wrapper accounting while an upstream
strategy loss can lower realizable reserve value before it is reported. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.SusdvMorpho

structure Position where
  reportedPrice : ℝ
  recoveryPrice : ℝ
  exitFee : ℝ
  lltv : ℝ
  collateral : ℝ
  debt : ℝ

def Position.oracleValue (p : Position) : ℝ := p.collateral * p.reportedPrice
def Position.recoveryValue (p : Position) : ℝ :=
  p.collateral * p.recoveryPrice * (1 - p.exitFee)
def Position.borrowLimit (p : Position) : ℝ := p.lltv * p.oracleValue
def Position.shortfall (p : Position) : ℝ := p.debt - p.recoveryValue
def Position.shortfallAfterDraw (p : Position) (draw : ℝ) : ℝ :=
  p.debt + draw - p.recoveryValue

/-- Holds by unfolding `Position.oracleValue`, which does not read
`recoveryPrice`. It records the modelling choice made in the definition and is
not a certified requirement. -/
theorem reported_price_is_recovery_invariant
    (p : Position) (r₁ r₂ : ℝ) :
    ({p with recoveryPrice := r₁} : Position).oracleValue =
      ({p with recoveryPrice := r₂} : Position).oracleValue := by
  rfl

theorem hidden_shortfall_at_reported_limit
    (p : Position)
    (atLimit : p.debt = p.borrowLimit)
    (recoveryBelowLimit :
      p.recoveryValue < p.lltv * p.oracleValue) :
    p.debt ≤ p.borrowLimit ∧ 0 < p.shortfall := by
  constructor
  · exact le_of_eq atLimit
  · unfold Position.shortfall
    rw [atLimit]
    exact sub_pos.mpr recoveryBelowLimit

theorem additional_draw_increases_shortfall_one_for_one
    (p : Position) (draw : ℝ) :
    p.shortfallAfterDraw draw - p.shortfall = draw := by
  unfold Position.shortfallAfterDraw Position.shortfall
  ring

def AllocationLossWitness : Prop :=
  let p : Position := ⟨1, 3 / 4, 1 / 1000, 193 / 200, 100, 94⟩
  p.oracleValue = 100 ∧
    p.borrowLimit = 193 / 2 ∧
    p.recoveryValue = 2997 / 40 ∧
    p.shortfall = 763 / 40 ∧
    p.shortfallAfterDraw (5 / 2) = 863 / 40

/-- A normalized full-allocation impairment witness: the oracle remains at one,
recovery is 0.75, and the 0.10% exit fee leaves 19.075 of current shortfall and
21.575 after a 2.5 stale draw. -/
theorem allocation_loss_witness : AllocationLossWitness := by
  norm_num [AllocationLossWitness, Position.oracleValue, Position.borrowLimit,
    Position.recoveryValue, Position.shortfall, Position.shortfallAfterDraw]

end Dovetail.Finance.EconomicRisk.SusdvMorpho
