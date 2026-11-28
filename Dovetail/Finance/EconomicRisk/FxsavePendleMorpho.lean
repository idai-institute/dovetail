import Dovetail.Prelude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-valued model of the deployed fxSP / fxSAVE / Pendle PT / Morpho
composition. The stability-pool NAV marks fxUSD and USDC, while the PT oracle
contains only a time discount. Solidity rounding, Curve EMA dynamics,
liquidation execution, and deployment correspondence are checked separately. -/
noncomputable section
namespace Dovetail.Finance.EconomicRisk.FxsavePendleMorpho

structure Pool where
  fxUsd : ℝ
  usdc : ℝ
  shares : ℝ

def Pool.nav (s : Pool) (fxUsdPrice usdcPrice : ℝ) : ℝ :=
  (s.fxUsd * fxUsdPrice + s.usdc * usdcPrice) / s.shares

/-- The stability-pool NAV decline is its pro-rata fxUSD exposure multiplied by
the fxUSD price decline. -/
theorem nav_loss_eq
    (s : Pool) (oldFxUsdPrice newFxUsdPrice usdcPrice : ℝ)
    (sharesPositive : 0 < s.shares) :
    s.nav oldFxUsdPrice usdcPrice - s.nav newFxUsdPrice usdcPrice =
      s.fxUsd * (oldFxUsdPrice - newFxUsdPrice) / s.shares := by
  have sharesNonzero : s.shares ≠ 0 := ne_of_gt sharesPositive
  unfold Pool.nav
  field_simp [sharesNonzero]
  ring

/-- The direct fxSAVE feed composes the ERC-4626 conversion with fxSP NAV. -/
def directFxsavePrice
    (fxspPerFxsave : ℝ) (s : Pool) (fxUsdPrice usdcPrice : ℝ) : ℝ :=
  fxspPerFxsave * s.nav fxUsdPrice usdcPrice

/-- Restates the definition of `directFxsavePrice`. It records the modelling
choice made in the definition and is not a certified requirement. -/
theorem direct_feed_tracks_pool_nav
    (fxspPerFxsave : ℝ) (s : Pool) (fxUsdPrice usdcPrice : ℝ) :
    directFxsavePrice fxspPerFxsave s fxUsdPrice usdcPrice =
      fxspPerFxsave * s.nav fxUsdPrice usdcPrice := by
  rfl

/-- The PT feed is the deterministic time discount alone. -/
def ptOracleAtFxUsdPrice (timeDiscount _fxUsdPrice : ℝ) : ℝ := timeDiscount

/-- Holds by unfolding `ptOracleAtFxUsdPrice`, which does not read that argument. It records
the modelling choice made in the definition and is not a certified requirement. -/
theorem pt_oracle_is_fxusd_price_invariant
    (timeDiscount firstPrice secondPrice : ℝ) :
    ptOracleAtFxUsdPrice timeDiscount firstPrice =
      ptOracleAtFxUsdPrice timeDiscount secondPrice := by
  rfl

/-- One matured PT settles into one fxSP accounting unit. -/
def ptFairValue (s : Pool) (fxUsdPrice usdcPrice : ℝ) : ℝ :=
  s.nav fxUsdPrice usdcPrice

def ptBorrowLimit (collateral lltv timeDiscount : ℝ) : ℝ :=
  lltv * collateral * timeDiscount

def ptFairCollateralValue
    (collateral : ℝ) (s : Pool) (fxUsdPrice usdcPrice : ℝ) : ℝ :=
  collateral * ptFairValue s fxUsdPrice usdcPrice

def ptShortfall
    (collateral debt : ℝ) (s : Pool) (fxUsdPrice usdcPrice : ℝ) : ℝ :=
  debt - ptFairCollateralValue collateral s fxUsdPrice usdcPrice

theorem pt_oracle_can_hide_fxsp_insolvency
    (collateral lltv timeDiscount : ℝ) (s : Pool)
    (fxUsdPrice usdcPrice : ℝ)
    (collateralPositive : 0 < collateral)
    (fairBelowLimit : s.nav fxUsdPrice usdcPrice < lltv * timeDiscount) :
    let debt := ptBorrowLimit collateral lltv timeDiscount
    ¬ ptBorrowLimit collateral lltv timeDiscount < debt ∧
      0 < ptShortfall collateral debt s fxUsdPrice usdcPrice := by
  dsimp [ptBorrowLimit, ptShortfall, ptFairCollateralValue, ptFairValue]
  constructor
  · exact lt_irrefl _
  · nlinarith

theorem additional_draw_increases_pt_shortfall_one_for_one
    (collateral debt draw : ℝ) (s : Pool) (fxUsdPrice usdcPrice : ℝ) :
    ptShortfall collateral (debt + draw) s fxUsdPrice usdcPrice -
        ptShortfall collateral debt s fxUsdPrice usdcPrice = draw := by
  unfold ptShortfall
  ring

def TwentyPercentFxUsdDepegWitness : Prop :=
  let pool : Pool := ⟨98, 2, 100⟩
  let collateral : ℝ := 100
  let lltv : ℝ := 915 / 1000
  let timeDiscount : ℝ := 99 / 100
  let fxUsdPrice : ℝ := 4 / 5
  let usdcPrice : ℝ := 1
  pool.nav fxUsdPrice usdcPrice = 201 / 250 ∧
    ptBorrowLimit collateral lltv timeDiscount = 18117 / 200 ∧
    ptFairCollateralValue collateral pool fxUsdPrice usdcPrice = 402 / 5 ∧
    ptShortfall collateral (ptBorrowLimit collateral lltv timeDiscount)
      pool fxUsdPrice usdcPrice = 2037 / 200 ∧
    ¬ ptBorrowLimit collateral lltv timeDiscount <
      ptBorrowLimit collateral lltv timeDiscount

/-- With 98% of pool units in fxUSD, a 20% fxUSD depeg makes fxSP worth 0.804.
At a 0.99 time-only oracle and 91.5% LLTV, 100 PT supports 90.585 debt while
realizing 80.4, leaving 10.185 of shortfall at the displayed limit. -/
theorem twenty_percent_fxusd_depeg_witness : TwentyPercentFxUsdDepegWitness := by
  norm_num [TwentyPercentFxUsdDepegWitness, Pool.nav, ptBorrowLimit,
    ptFairCollateralValue, ptFairValue, ptShortfall]

end Dovetail.Finance.EconomicRisk.FxsavePendleMorpho
