import Dovetail.Prelude

/-! Economic liquidation model for E-Pay USD.P's auxiliary Manager. The model
uses exact real-valued accounting and isolates the liquidator's payoff from
authorization, oracle freshness, gas-market execution, and token rounding. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.EPay

structure Position where
  debt : ℝ
  collateral : ℝ
  stablePrice : ℝ
  executionCost : ℝ

def Position.Liquidatable (s : Position) : Prop := s.collateral < s.debt

/-- Dollar payoff when the liquidator burns all debt and receives all collateral. -/
def Position.profit (s : Position) : ℝ :=
  s.collateral - s.stablePrice * s.debt - s.executionCost

def Position.breakEvenPrice (s : Position) : ℝ :=
  (s.collateral - s.executionCost) / s.debt

theorem nonnegative_iff_price_le_breakEven (s : Position) (debtPositive : 0 < s.debt) :
    0 ≤ s.profit ↔ s.stablePrice ≤ s.breakEvenPrice := by
  rw [Position.breakEvenPrice, (le_div_iff₀ debtPositive)]
  unfold Position.profit
  constructor <;> intro h <;> linarith

/-- At the intended dollar peg, every eligible liquidation loses money even
before a positive execution cost is added. -/
theorem liquidation_loses_at_peg (s : Position)
    (costNonnegative : 0 ≤ s.executionCost) (eligible : s.Liquidatable)
    (atPeg : s.stablePrice = 1) : s.profit < 0 := by
  unfold Position.Liquidatable at eligible
  unfold Position.profit
  rw [atPeg]
  linarith

/-- A non-loss-making liquidation of an undercollateralized position requires
the stablecoin itself to trade below one dollar. -/
theorem profitable_requires_stablecoin_discount (s : Position)
    (debtPositive : 0 < s.debt) (costNonnegative : 0 ≤ s.executionCost)
    (eligible : s.Liquidatable) (nonnegative : 0 ≤ s.profit) :
    s.stablePrice < 1 := by
  unfold Position.Liquidatable at eligible
  unfold Position.profit at nonnegative
  nlinarith

/-- Concrete, comfortably non-rounding-sensitive witness: a $95 collateral
position against 100 USD.P loses $5 at peg and gains $5 only at a $0.90 price. -/
def ConcreteWitness : Prop :=
    let atPeg : Position := ⟨100, 95, 1, 0⟩
    let discounted : Position := ⟨100, 95, 9 / 10, 0⟩
    atPeg.Liquidatable ∧ atPeg.profit = -5 ∧
      discounted.Liquidatable ∧ discounted.profit = 5

theorem concrete_witness : ConcreteWitness := by
  norm_num [ConcreteWitness, Position.Liquidatable, Position.profit]

end Dovetail.Finance.EconomicRisk.EPay
