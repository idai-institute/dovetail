import Dovetail.Finance.EconomicRisk.EPay
import Dovetail.Finance.EconomicRisk.StableBase
import Dovetail.Finance.EconomicRisk.JuiceDollar
import Dovetail.Finance.EconomicRisk.Goldfinch
import Dovetail.Finance.EconomicRisk.Clearpool
import Dovetail.Finance.EconomicRisk.Wildcat
import Dovetail.Finance.EconomicRisk.Fraxlend
import Dovetail.Finance.EconomicRisk.MapleMorpho
import Dovetail.Finance.EconomicRisk.Usd3PendleMorpho
import Dovetail.Finance.EconomicRisk.FxsavePendleMorpho
import Dovetail.Finance.EconomicRisk.AguaMorpho
import Dovetail.Finance.EconomicRisk.MoriniMorpho
import Dovetail.Finance.EconomicRisk.EutblMorpho
import Dovetail.Finance.EconomicRisk.YnrwaxEuler
import Dovetail.Finance.EconomicRisk.SusdvMorpho
import Dovetail.Protocol.CertificateBuilders

/-! Independently certified economic-risk models. The reference arena is
inert because the requirements quantify directly over each protocol's economic
transition functions. Deployment/source correspondence remains an external
review obligation and is not promoted to a theorem. -/
noncomputable section
namespace Dovetail.Examples.EconomicRisks
open Verification

abbrev arena : Arena 1 where
  State := Unit
  Event := Unit
  Action _ := Unit
  EnvAction := Unit
  PrivateType _ := Unit
  View _ := Unit
  EnvView := Unit
  initial _ := PMF.pure ()
  step _ _ _ := PMF.pure ((), [])
  observe _ _ := ()
  envObserve _ := ()

abbrev context : OperationalContext arena where
  prior := PMF.pure (fun _ => ())
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (), Set.mem_univ _⟩
  horizon := 0
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev model : Model 1 := ⟨arena, context, fun _ _ _ => PMF.pure (),
  "Exact real-valued mechanism abstractions reconstructed from public contract source and documentation. Certificates prove algebraic possibility or conditional persistence, not deployed bytecode equivalence, oracle behavior, transaction inclusion, token rounding, legal recovery, empirical likelihood, severity, or disclosure novelty."⟩

def epayRequirements : List (Requirement model) := [
  ⟨"epay/liquidation-loses-at-peg", ∀ s : Finance.EconomicRisk.EPay.Position,
    0 ≤ s.executionCost → s.Liquidatable → s.stablePrice = 1 → s.profit < 0⟩,
  ⟨"epay/nonloss-requires-stablecoin-discount", ∀ s : Finance.EconomicRisk.EPay.Position,
    0 < s.debt → 0 ≤ s.executionCost → s.Liquidatable → 0 ≤ s.profit → s.stablePrice < 1⟩,
  ⟨"epay/concrete-95-percent-collateral-witness", Finance.EconomicRisk.EPay.ConcreteWitness⟩]

abbrev epayBundle : Bundle 1 := ⟨model, epayRequirements, by simp [epayRequirements], by decide⟩

theorem epayCertificate : Certificate epayBundle := by
  apply certify_cons (fun s => Finance.EconomicRisk.EPay.liquidation_loses_at_peg s)
  apply certify_cons (fun s => Finance.EconomicRisk.EPay.profitable_requires_stablecoin_discount s)
  apply certify_cons Finance.EconomicRisk.EPay.concrete_witness
  exact certify_nil

def stableBaseRequirements : List (Requirement model) := [
  ⟨"stablebase/underpeg-repayment-profitable", ∀ price repaid : ℝ,
    price < 1 → 0 < repaid → 0 < Finance.EconomicRisk.StableBase.repaymentBenefit price repaid⟩,
  ⟨"stablebase/repayment-only-path-cannot-enable-redemption", ∀ threshold initialDebt finalDebt : ℝ,
    initialDebt ≤ threshold → finalDebt ≤ initialDebt →
      ¬ Finance.EconomicRisk.StableBase.redemptionEnabled threshold finalDebt⟩,
  ⟨"stablebase/incentive-moves-debt-away-from-threshold", ∀ threshold debt price repaid : ℝ,
    debt ≤ threshold → price < 1 → 0 < repaid → repaid ≤ debt →
      0 < Finance.EconomicRisk.StableBase.repaymentBenefit price repaid ∧
      Finance.EconomicRisk.StableBase.debtAfterRepay debt repaid < debt ∧
      0 ≤ Finance.EconomicRisk.StableBase.debtAfterRepay debt repaid ∧
      ¬ Finance.EconomicRisk.StableBase.redemptionEnabled threshold
        (Finance.EconomicRisk.StableBase.debtAfterRepay debt repaid)⟩,
  ⟨"stablebase/concrete-bootstrap-witness", Finance.EconomicRisk.StableBase.ConcreteBootstrapWitness⟩]

abbrev stableBaseBundle : Bundle 1 :=
  ⟨model, stableBaseRequirements, by simp [stableBaseRequirements], by decide⟩

theorem stableBaseCertificate : Certificate stableBaseBundle := by
  apply certify_cons (fun _ _ => Finance.EconomicRisk.StableBase.underpeg_repayment_profitable)
  apply certify_cons (fun _ _ _ => Finance.EconomicRisk.StableBase.repayment_only_path_stays_bootstrap)
  apply certify_cons (fun _ _ _ _ => Finance.EconomicRisk.StableBase.incentive_moves_away_from_threshold)
  apply certify_cons Finance.EconomicRisk.StableBase.concrete_bootstrap_witness
  exact certify_nil

def juiceDollarRequirements : List (Requirement model) := [
  ⟨"juicedollar/depeg-arbitrage-positive", ∀ price q : ℝ,
    price < 1 → 0 < q → 0 < Finance.EconomicRisk.JuiceDollar.arbitrageProfit price q⟩,
  ⟨"juicedollar/reserve-loss-equals-arbitrage-profit",
    ∀ (s : Finance.EconomicRisk.JuiceDollar.Reserves) (price q : ℝ),
    Finance.EconomicRisk.JuiceDollar.Reserves.marketValue price s -
      Finance.EconomicRisk.JuiceDollar.Reserves.marketValue price (s.crossRedeem q) =
      Finance.EconomicRisk.JuiceDollar.arbitrageProfit price q⟩,
  ⟨"juicedollar/first-mover-can-drain-healthy-reserve",
    ∀ (s : Finance.EconomicRisk.JuiceDollar.Reserves) (healthyMinted headroom : ℝ),
    0 ≤ s.healthy → s.healthy ≤ healthyMinted → s.healthy ≤ headroom →
      Finance.EconomicRisk.JuiceDollar.feasible
        s.healthy healthyMinted headroom s.healthy ∧
      (s.crossRedeem s.healthy).healthy = 0⟩,
  ⟨"juicedollar/concrete-cross-bridge-witness", Finance.EconomicRisk.JuiceDollar.ConcreteCrossBridgeWitness⟩]

abbrev juiceDollarBundle : Bundle 1 :=
  ⟨model, juiceDollarRequirements, by simp [juiceDollarRequirements], by decide⟩

theorem juiceDollarCertificate : Certificate juiceDollarBundle := by
  apply certify_cons (fun _ _ => Finance.EconomicRisk.JuiceDollar.depeg_arbitrage_positive)
  apply certify_cons Finance.EconomicRisk.JuiceDollar.reserve_loss_equals_profit
  apply certify_cons Finance.EconomicRisk.JuiceDollar.first_mover_can_drain_healthy
  apply certify_cons Finance.EconomicRisk.JuiceDollar.concrete_cross_bridge_witness
  exact certify_nil

def goldfinchRequirements : List (Requirement model) := [
  ⟨"goldfinch/exiting-cohort-avoids-pending-loss", ∀ s : Finance.EconomicRisk.Goldfinch.Epoch,
    s.Valid → 0 < s.exitTransfer⟩,
  ⟨"goldfinch/residual-holders-absorb-transfer", ∀ s : Finance.EconomicRisk.Goldfinch.Epoch,
    s.Valid → s.lossFirstRemainingValue - s.checkpointFirstRemainingValue = s.exitTransfer⟩,
  ⟨"goldfinch/checkpoint-first-lowers-residual-price", ∀ s : Finance.EconomicRisk.Goldfinch.Epoch,
    s.Valid → s.checkpointFirstRemainingPrice < s.lossFirstPrice⟩,
  ⟨"goldfinch/zero-cash-blocks-positive-queue", ∀ s : Finance.EconomicRisk.Goldfinch.Epoch,
    0 < s.queuedShares → 0 < s.sharePrice → s.availableCash = 0 → s.checkpointedPayout = 0⟩,
  ⟨"goldfinch/concrete-20-percent-exit-witness", Finance.EconomicRisk.Goldfinch.ConcreteEpochWitness⟩]

abbrev goldfinchBundle : Bundle 1 :=
  ⟨model, goldfinchRequirements, by simp [goldfinchRequirements], by decide⟩

theorem goldfinchCertificate : Certificate goldfinchBundle := by
  apply certify_cons Finance.EconomicRisk.Goldfinch.exiting_cohort_avoids_loss
  apply certify_cons Finance.EconomicRisk.Goldfinch.residual_holders_absorb_transfer
  apply certify_cons Finance.EconomicRisk.Goldfinch.remaining_price_strictly_lower
  apply certify_cons Finance.EconomicRisk.Goldfinch.zero_cash_blocks_positive_queue
  apply certify_cons Finance.EconomicRisk.Goldfinch.concrete_epoch_witness
  exact certify_nil

def clearpoolRequirements : List (Requirement model) := [
  ⟨"clearpool/trigger-withdrawal-is-feasible", ∀ threshold debt supply : ℝ,
    0 < debt → 0 < threshold → threshold ≤ 1 → debt < threshold * supply →
      Finance.EconomicRisk.Clearpool.feasibleWithdrawal debt supply
        (Finance.EconomicRisk.Clearpool.triggerWithdrawal threshold debt supply)⟩,
  ⟨"clearpool/trigger-withdrawal-reaches-warning", ∀ threshold debt supply : ℝ,
    0 < threshold → Finance.EconomicRisk.Clearpool.warning threshold debt
      (Finance.EconomicRisk.Clearpool.supplyAfterWithdrawal supply
        (Finance.EconomicRisk.Clearpool.triggerWithdrawal threshold debt supply))⟩,
  ⟨"clearpool/85-to-99-percent-exact", ∀ supply : ℝ,
    Finance.EconomicRisk.Clearpool.triggerWithdrawal (99 / 100) (85 / 100 * supply) supply =
        14 / 99 * supply ∧
      Finance.EconomicRisk.Clearpool.liquidCash (85 / 100 * supply)
        (Finance.EconomicRisk.Clearpool.supplyAfterWithdrawal supply
          (Finance.EconomicRisk.Clearpool.triggerWithdrawal (99 / 100) (85 / 100 * supply) supply)) =
        17 / 1980 * supply⟩,
  ⟨"clearpool/solvent-borrower-can-be-warned", ∀ supply netWorth : ℝ,
    0 < supply → 85 / 100 * supply ≤ netWorth →
      Finance.EconomicRisk.Clearpool.feasibleWithdrawal (85 / 100 * supply) supply (14 / 99 * supply) ∧
      Finance.EconomicRisk.Clearpool.warning (99 / 100) (85 / 100 * supply)
        (Finance.EconomicRisk.Clearpool.supplyAfterWithdrawal supply (14 / 99 * supply)) ∧
      85 / 100 * supply ≤ netWorth⟩]

abbrev clearpoolBundle : Bundle 1 :=
  ⟨model, clearpoolRequirements, by simp [clearpoolRequirements], by decide⟩

theorem clearpoolCertificate : Certificate clearpoolBundle := by
  apply certify_cons (fun _ _ _ => Finance.EconomicRisk.Clearpool.trigger_is_feasible)
  apply certify_cons (fun _ _ _ => Finance.EconomicRisk.Clearpool.trigger_reaches_warning)
  apply certify_cons Finance.EconomicRisk.Clearpool.target_utilization_exact
  apply certify_cons Finance.EconomicRisk.Clearpool.solvent_borrower_can_be_warned
  exact certify_nil

def wildcatRequirements : List (Requirement model) := [
  ⟨"wildcat/withdrawal-shortfall-identity", ∀ ratio supply withdrawn : ℝ,
    Finance.EconomicRisk.Wildcat.reserveShortfall ratio supply withdrawn = (1 - ratio) * withdrawn⟩,
  ⟨"wildcat/positive-withdrawal-causes-delinquency", ∀ ratio supply withdrawn : ℝ,
    Finance.EconomicRisk.Wildcat.fundedAtMinimum ratio supply withdrawn →
      Finance.EconomicRisk.Wildcat.delinquent (Finance.EconomicRisk.Wildcat.initialAssets ratio supply)
        (Finance.EconomicRisk.Wildcat.postWithdrawalRequired ratio supply withdrawn)⟩,
  ⟨"wildcat/cure-amount-is-exact", ∀ ratio supply withdrawn : ℝ,
    Finance.EconomicRisk.Wildcat.initialAssets ratio supply + Finance.EconomicRisk.Wildcat.cureAmount ratio withdrawn =
      Finance.EconomicRisk.Wildcat.postWithdrawalRequired ratio supply withdrawn⟩,
  ⟨"wildcat/retained-balance-earns-conditional-penalty", ∀ rate duration retained : ℝ,
    0 < rate → 0 < duration → 0 < retained →
      0 < Finance.EconomicRisk.Wildcat.penaltyGain rate duration retained⟩,
  ⟨"wildcat/concrete-one-percent-trigger-witness", Finance.EconomicRisk.Wildcat.ConcreteWithdrawalWitness⟩]

abbrev wildcatBundle : Bundle 1 :=
  ⟨model, wildcatRequirements, by simp [wildcatRequirements], by decide⟩

theorem wildcatCertificate : Certificate wildcatBundle := by
  apply certify_cons Finance.EconomicRisk.Wildcat.shortfall_eq
  apply certify_cons (fun _ _ _ => Finance.EconomicRisk.Wildcat.positive_withdrawal_causes_delinquency)
  apply certify_cons Finance.EconomicRisk.Wildcat.cure_exact
  apply certify_cons (fun _ _ _ => Finance.EconomicRisk.Wildcat.retained_balance_earns_penalty)
  apply certify_cons Finance.EconomicRisk.Wildcat.concrete_withdrawal_witness
  exact certify_nil

def fraxlendRequirements : List (Requirement model) := [
  ⟨"fraxlend/lender-withdrawal-raises-utilization", ∀ debt assets withdrawn : ℝ,
    0 < debt → 0 < withdrawn → 0 < assets - withdrawn →
      Finance.EconomicRisk.Fraxlend.utilization debt assets <
        Finance.EconomicRisk.Fraxlend.utilization debt
          (Finance.EconomicRisk.Fraxlend.assetsAfterWithdrawal assets withdrawn)⟩,
  ⟨"fraxlend/all-idle-cash-reaches-full-utilization", ∀ debt assets : ℝ,
    0 < debt → debt < assets →
      Finance.EconomicRisk.Fraxlend.utilization debt
        (Finance.EconomicRisk.Fraxlend.assetsAfterWithdrawal assets
          (Finance.EconomicRisk.Fraxlend.idleCash assets debt)) = 1⟩,
  ⟨"fraxlend/redeposit-preserves-updated-rate", ∀ s increase assets withdrawn,
    (Finance.EconomicRisk.Fraxlend.redeposit
      (Finance.EconomicRisk.Fraxlend.updateRate s increase) assets withdrawn).1.fullUtilizationRate =
        s.fullUtilizationRate + increase⟩,
  ⟨"fraxlend/higher-endpoint-increases-borrower-debt",
    ∀ debt oldRate newRate duration : ℝ,
      0 < debt → 0 < duration → oldRate < newRate →
        0 < Finance.EconomicRisk.Fraxlend.intervalInterest debt newRate duration -
          Finance.EconomicRisk.Fraxlend.intervalInterest debt oldRate duration⟩,
  ⟨"fraxlend/retained-lender-captures-extra-interest",
    ∀ retained fee extra : ℝ, 0 < retained → fee < 1 → 0 < extra →
      0 < Finance.EconomicRisk.Fraxlend.lenderGain retained fee extra⟩,
  ⟨"fraxlend/concrete-full-utilization-witness",
    Finance.EconomicRisk.Fraxlend.ConcreteWithdrawalWitness⟩]

abbrev fraxlendBundle : Bundle 1 :=
  ⟨model, fraxlendRequirements, by simp [fraxlendRequirements], by decide⟩

theorem fraxlendCertificate : Certificate fraxlendBundle := by
  apply certify_cons (fun _ _ _ => Finance.EconomicRisk.Fraxlend.withdrawal_raises_utilization)
  apply certify_cons (fun _ _ => Finance.EconomicRisk.Fraxlend.all_idle_cash_reaches_full_utilization)
  apply certify_cons Finance.EconomicRisk.Fraxlend.redeposit_preserves_updated_rate
  apply certify_cons (fun _ _ _ _ => Finance.EconomicRisk.Fraxlend.higher_endpoint_increases_borrower_debt)
  apply certify_cons (fun _ _ _ => Finance.EconomicRisk.Fraxlend.retained_lender_captures_extra_interest)
  apply certify_cons Finance.EconomicRisk.Fraxlend.concrete_withdrawal_witness
  exact certify_nil

def mapleMorphoRequirements : List (Requirement model) := [
  ⟨"maple-morpho/gross-minus-exit-price-equals-impairment-per-share",
    ∀ s : Finance.EconomicRisk.MapleMorpho.State, 0 < s.totalShares →
      s.oraclePrice - s.exitPrice = s.unrealizedLosses / s.totalShares⟩,
  ⟨"maple-morpho/gross-minus-exit-collateral-value-is-pro-rata-impairment",
    ∀ s : Finance.EconomicRisk.MapleMorpho.State, 0 < s.totalShares →
      s.oracleCollateralValue - s.exitCollateralValue =
        s.collateralShares * s.unrealizedLosses / s.totalShares⟩,
  ⟨"maple-morpho/impairment-above-equity-buffer-creates-shortfall",
    ∀ s : Finance.EconomicRisk.MapleMorpho.State, s.Valid →
      (1 - s.lltv) * s.grossAssets < s.unrealizedLosses →
        0 < s.maxLeveredShortfall⟩,
  ⟨"maple-morpho/oracle-can-hide-exit-insolvency",
    ∀ s : Finance.EconomicRisk.MapleMorpho.State, s.Valid →
      (1 - s.lltv) * s.grossAssets < s.unrealizedLosses →
        ¬ s.borrowLimit < s.borrowLimit ∧ s.exitCollateralValue < s.borrowLimit⟩,
  ⟨"maple-morpho/discount-acquisition-profit-equals-lender-shortfall",
    ∀ s : Finance.EconomicRisk.MapleMorpho.State,
      s.discountAcquisitionProfit = s.maxLeveredShortfall⟩,
  ⟨"maple-morpho/concrete-20-percent-impairment-witness",
    Finance.EconomicRisk.MapleMorpho.TwentyPercentWitness⟩]

abbrev mapleMorphoBundle : Bundle 1 :=
  ⟨model, mapleMorphoRequirements, by simp [mapleMorphoRequirements], by decide⟩

theorem mapleMorphoCertificate : Certificate mapleMorphoBundle := by
  apply certify_cons Finance.EconomicRisk.MapleMorpho.price_gap_eq
  apply certify_cons Finance.EconomicRisk.MapleMorpho.collateral_gap_eq
  apply certify_cons Finance.EconomicRisk.MapleMorpho.impairment_exceeding_equity_buffer_creates_shortfall
  apply certify_cons Finance.EconomicRisk.MapleMorpho.oracle_can_hide_exit_insolvency
  apply certify_cons Finance.EconomicRisk.MapleMorpho.acquisition_profit_equals_lender_shortfall
  apply certify_cons Finance.EconomicRisk.MapleMorpho.twenty_percent_witness
  exact certify_nil

def usd3PendleMorphoRequirements : List (Requirement model) := [
  ⟨"usd3-pendle-morpho/senior-loss-is-residual-writeoff-over-senior-assets",
    ∀ s : Finance.EconomicRisk.Usd3PendleMorpho.LossState, s.Valid →
      1 - s.seniorRecovery =
        (s.writeoff - s.juniorBuffer) /
          (s.grossAssets - s.juniorBuffer)⟩,
  ⟨"usd3-pendle-morpho/senior-recovery-remains-between-zero-and-one",
    ∀ s : Finance.EconomicRisk.Usd3PendleMorpho.LossState, s.Valid →
      0 < s.seniorRecovery ∧ s.seniorRecovery < 1⟩,
  ⟨"usd3-pendle-morpho/direct-price-gap-before-report",
    ∀ (storedPrice : ℝ) (s : Finance.EconomicRisk.Usd3PendleMorpho.LossState),
      s.Valid →
      Finance.EconomicRisk.Usd3PendleMorpho.directOracleBeforeReport storedPrice -
          Finance.EconomicRisk.Usd3PendleMorpho.directFairPrice
            storedPrice s.seniorRecovery =
        storedPrice * (s.writeoff - s.juniorBuffer) /
          (s.grossAssets - s.juniorBuffer)⟩,
  ⟨"usd3-pendle-morpho/pt-redemption-tracks-usd3-recovery",
    ∀ pyIndex recovery : ℝ, pyIndex ≠ 0 →
      Finance.EconomicRisk.Usd3PendleMorpho.ptRedemptionValue pyIndex recovery =
        recovery⟩,
  ⟨"usd3-pendle-morpho/time-only-oracle-is-recovery-invariant",
    ∀ timeDiscount firstRecovery secondRecovery : ℝ,
      Finance.EconomicRisk.Usd3PendleMorpho.ptOracleAtRecovery
          timeDiscount firstRecovery =
        Finance.EconomicRisk.Usd3PendleMorpho.ptOracleAtRecovery
          timeDiscount secondRecovery⟩,
  ⟨"usd3-pendle-morpho/additional-draw-increases-shortfall-one-for-one",
    ∀ (p : Finance.EconomicRisk.Usd3PendleMorpho.Position) (draw : ℝ),
      (p.afterDraw draw).shortfall - p.shortfall = draw⟩,
  ⟨"usd3-pendle-morpho/max-draw-payoff-is-stale-value-gap",
    ∀ collateral debt lltv oraclePrice fairPrice : ℝ,
      0 < collateral → debt ≤ collateral * fairPrice →
        fairPrice < lltv * oraclePrice →
          let p : Finance.EconomicRisk.Usd3PendleMorpho.Position :=
            ⟨collateral, debt, lltv, oraclePrice, fairPrice⟩
          let draw := p.borrowLimit - p.debt
          p.incrementalDrawPayoff draw =
              collateral * (lltv * oraclePrice - fairPrice) ∧
            0 < p.incrementalDrawPayoff draw⟩,
  ⟨"usd3-pendle-morpho/pt-oracle-can-hide-redemption-insolvency",
    ∀ collateral lltv timeDiscount recovery : ℝ,
      0 < collateral → recovery < lltv * timeDiscount →
        let p : Finance.EconomicRisk.Usd3PendleMorpho.Position :=
          ⟨collateral, lltv * collateral * timeDiscount, lltv,
            Finance.EconomicRisk.Usd3PendleMorpho.ptOraclePrice timeDiscount,
            recovery⟩
        ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall⟩,
  ⟨"usd3-pendle-morpho/concrete-40-percent-writeoff-witness",
    Finance.EconomicRisk.Usd3PendleMorpho.FortyPercentWriteoffWitness⟩]

abbrev usd3PendleMorphoBundle : Bundle 1 :=
  ⟨model, usd3PendleMorphoRequirements,
    by simp [usd3PendleMorphoRequirements], by decide⟩

theorem usd3PendleMorphoCertificate : Certificate usd3PendleMorphoBundle := by
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.senior_loss_eq_residual_writeoff
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.senior_recovery_between_zero_and_one
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.direct_price_gap_before_report
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.pt_redemption_tracks_usd3_recovery
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.time_only_oracle_is_recovery_invariant
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.additional_draw_increases_shortfall_one_for_one
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.max_draw_payoff_eq_stale_value_gap
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.pt_oracle_can_hide_redemption_insolvency
  apply certify_cons Finance.EconomicRisk.Usd3PendleMorpho.forty_percent_writeoff_witness
  exact certify_nil

def fxsavePendleMorphoRequirements : List (Requirement model) := [
  ⟨"fxsave-pendle-morpho/fxsp-nav-loss-is-pro-rata-fxusd-price-loss",
    ∀ (s : Finance.EconomicRisk.FxsavePendleMorpho.Pool)
      (oldFxUsdPrice newFxUsdPrice usdcPrice : ℝ),
      0 < s.shares →
      s.nav oldFxUsdPrice usdcPrice - s.nav newFxUsdPrice usdcPrice =
        s.fxUsd * (oldFxUsdPrice - newFxUsdPrice) / s.shares⟩,
  ⟨"fxsave-pendle-morpho/direct-feed-tracks-fxsp-nav",
    ∀ (fxspPerFxsave : ℝ) (s : Finance.EconomicRisk.FxsavePendleMorpho.Pool)
      (fxUsdPrice usdcPrice : ℝ),
      Finance.EconomicRisk.FxsavePendleMorpho.directFxsavePrice
          fxspPerFxsave s fxUsdPrice usdcPrice =
        fxspPerFxsave * s.nav fxUsdPrice usdcPrice⟩,
  ⟨"fxsave-pendle-morpho/time-only-pt-oracle-is-fxusd-price-invariant",
    ∀ timeDiscount firstPrice secondPrice : ℝ,
      Finance.EconomicRisk.FxsavePendleMorpho.ptOracleAtFxUsdPrice
          timeDiscount firstPrice =
        Finance.EconomicRisk.FxsavePendleMorpho.ptOracleAtFxUsdPrice
          timeDiscount secondPrice⟩,
  ⟨"fxsave-pendle-morpho/pt-oracle-can-hide-fxsp-insolvency",
    ∀ collateral lltv timeDiscount : ℝ,
      ∀ (s : Finance.EconomicRisk.FxsavePendleMorpho.Pool)
        (fxUsdPrice usdcPrice : ℝ),
        0 < collateral → s.nav fxUsdPrice usdcPrice < lltv * timeDiscount →
          let debt := Finance.EconomicRisk.FxsavePendleMorpho.ptBorrowLimit
            collateral lltv timeDiscount
          ¬ Finance.EconomicRisk.FxsavePendleMorpho.ptBorrowLimit
              collateral lltv timeDiscount < debt ∧
            0 < Finance.EconomicRisk.FxsavePendleMorpho.ptShortfall
              collateral debt s fxUsdPrice usdcPrice⟩,
  ⟨"fxsave-pendle-morpho/additional-draw-increases-shortfall-one-for-one",
    ∀ collateral debt draw : ℝ,
      ∀ (s : Finance.EconomicRisk.FxsavePendleMorpho.Pool)
        (fxUsdPrice usdcPrice : ℝ),
        Finance.EconomicRisk.FxsavePendleMorpho.ptShortfall
            collateral (debt + draw) s fxUsdPrice usdcPrice -
          Finance.EconomicRisk.FxsavePendleMorpho.ptShortfall
            collateral debt s fxUsdPrice usdcPrice = draw⟩,
  ⟨"fxsave-pendle-morpho/concrete-20-percent-fxusd-depeg-witness",
    Finance.EconomicRisk.FxsavePendleMorpho.TwentyPercentFxUsdDepegWitness⟩]

abbrev fxsavePendleMorphoBundle : Bundle 1 :=
  ⟨model, fxsavePendleMorphoRequirements,
    by simp [fxsavePendleMorphoRequirements], by decide⟩

theorem fxsavePendleMorphoCertificate : Certificate fxsavePendleMorphoBundle := by
  apply certify_cons Finance.EconomicRisk.FxsavePendleMorpho.nav_loss_eq
  apply certify_cons Finance.EconomicRisk.FxsavePendleMorpho.direct_feed_tracks_pool_nav
  apply certify_cons Finance.EconomicRisk.FxsavePendleMorpho.pt_oracle_is_fxusd_price_invariant
  apply certify_cons Finance.EconomicRisk.FxsavePendleMorpho.pt_oracle_can_hide_fxsp_insolvency
  apply certify_cons Finance.EconomicRisk.FxsavePendleMorpho.additional_draw_increases_pt_shortfall_one_for_one
  apply certify_cons Finance.EconomicRisk.FxsavePendleMorpho.twenty_percent_fxusd_depeg_witness
  exact certify_nil

def aguaMorphoRequirements : List (Requirement model) := [
  ⟨"agua-morpho/virtual-price-is-recovery-invariant",
    ∀ accruedFactor firstRecovery secondRecovery : ℝ,
      Finance.EconomicRisk.AguaMorpho.virtualPriceAtRecovery accruedFactor firstRecovery =
        Finance.EconomicRisk.AguaMorpho.virtualPriceAtRecovery accruedFactor secondRecovery⟩,
  ⟨"agua-morpho/additional-draw-increases-shortfall-one-for-one",
    ∀ (p : Finance.EconomicRisk.AguaMorpho.Position) (draw : ℝ),
      (p.afterDraw draw).shortfall - p.shortfall = draw⟩,
  ⟨"agua-morpho/deterministic-oracle-can-hide-strategy-loss",
    ∀ collateral lltv virtualPrice recoveryPrice : ℝ,
      0 < collateral → recoveryPrice < lltv * virtualPrice →
        let p : Finance.EconomicRisk.AguaMorpho.Position :=
          ⟨collateral, lltv * collateral * virtualPrice, lltv,
            virtualPrice, recoveryPrice⟩
        ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall⟩,
  ⟨"agua-morpho/recovery-at-or-above-lltv-prevents-shortfall",
    ∀ p : Finance.EconomicRisk.AguaMorpho.Position,
      0 ≤ p.collateralShares → p.debt ≤ p.borrowLimit →
      p.lltv * p.virtualPrice ≤ p.recoveryPrice → p.shortfall ≤ 0⟩,
  ⟨"agua-morpho/pledged-collateral-profitable-below-limit",
    ∀ collateral lltv virtualPrice recoveryPrice : ℝ,
      0 < collateral → recoveryPrice < lltv * virtualPrice →
      0 < Finance.EconomicRisk.AguaMorpho.pledgedCollateralSurplus
        collateral lltv virtualPrice recoveryPrice⟩,
  ⟨"agua-morpho/concrete-20-percent-loss-witness",
    Finance.EconomicRisk.AguaMorpho.TwentyPercentLossWitness⟩]

abbrev aguaMorphoBundle : Bundle 1 :=
  ⟨model, aguaMorphoRequirements, by simp [aguaMorphoRequirements], by decide⟩

theorem aguaMorphoCertificate : Certificate aguaMorphoBundle := by
  apply certify_cons Finance.EconomicRisk.AguaMorpho.virtual_price_is_recovery_invariant
  apply certify_cons Finance.EconomicRisk.AguaMorpho.additional_draw_increases_shortfall_one_for_one
  apply certify_cons Finance.EconomicRisk.AguaMorpho.deterministic_oracle_can_hide_strategy_loss
  apply certify_cons Finance.EconomicRisk.AguaMorpho.recovery_at_or_above_lltv_prevents_shortfall
  apply certify_cons Finance.EconomicRisk.AguaMorpho.pledged_collateral_is_profitable_below_limit
  apply certify_cons Finance.EconomicRisk.AguaMorpho.twenty_percent_loss_witness
  exact certify_nil

def moriniMorphoRequirements : List (Requirement model) := [
  ⟨"morini-morpho/stale-price-is-recovery-invariant",
    ∀ storedAnswer firstRecovery secondRecovery : ℝ,
      Finance.EconomicRisk.MoriniMorpho.staleOraclePrice storedAnswer firstRecovery =
        Finance.EconomicRisk.MoriniMorpho.staleOraclePrice storedAnswer secondRecovery⟩,
  ⟨"morini-morpho/additional-draw-increases-shortfall-one-for-one",
    ∀ (p : Finance.EconomicRisk.MoriniMorpho.Position) (draw : ℝ),
      (p.afterDraw draw).shortfall - p.shortfall = draw⟩,
  ⟨"morini-morpho/stale-oracle-hides-shortfall-below-lltv",
    ∀ collateral lltv recovery : ℝ,
      0 < collateral → recovery < lltv →
        let p : Finance.EconomicRisk.MoriniMorpho.Position :=
          ⟨collateral, lltv * collateral, lltv, recovery⟩
        ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall⟩,
  ⟨"morini-morpho/lltv-buffer-absorbs-loss",
    ∀ p : Finance.EconomicRisk.MoriniMorpho.Position,
      0 ≤ p.markedCollateral → p.debt ≤ p.borrowLimit →
      p.lltv ≤ p.recovery → p.shortfall ≤ 0⟩,
  ⟨"morini-morpho/concrete-50-percent-loss-witness",
    Finance.EconomicRisk.MoriniMorpho.FiftyPercentLossWitness⟩]

abbrev moriniMorphoBundle : Bundle 1 :=
  ⟨model, moriniMorphoRequirements, by simp [moriniMorphoRequirements], by decide⟩

theorem moriniMorphoCertificate : Certificate moriniMorphoBundle := by
  apply certify_cons Finance.EconomicRisk.MoriniMorpho.stale_price_is_recovery_invariant
  apply certify_cons Finance.EconomicRisk.MoriniMorpho.additional_draw_increases_shortfall_one_for_one
  apply certify_cons Finance.EconomicRisk.MoriniMorpho.stale_oracle_hides_shortfall_below_lltv
  apply certify_cons Finance.EconomicRisk.MoriniMorpho.lltv_buffer_absorbs_loss
  apply certify_cons Finance.EconomicRisk.MoriniMorpho.fifty_percent_loss_witness
  exact certify_nil

def eutblMorphoRequirements : List (Requirement model) := [
  ⟨"eutbl-morpho/stored-nav-is-recovery-invariant",
    ∀ storedNav firstRecovery secondRecovery : ℝ,
      Finance.EconomicRisk.EutblMorpho.storedNavAtRecovery storedNav firstRecovery =
        Finance.EconomicRisk.EutblMorpho.storedNavAtRecovery storedNav secondRecovery⟩,
  ⟨"eutbl-morpho/recovery-below-lltv-creates-hidden-shortfall",
    ∀ collateral lltv recovery : ℝ,
      0 < collateral → recovery < lltv →
        let p := Finance.EconomicRisk.EutblMorpho.Position.atLimit
          collateral lltv recovery
        ¬ p.borrowLimit < p.debt ∧ 0 < p.shortfall⟩,
  ⟨"eutbl-morpho/lltv-buffer-prevents-shortfall",
    ∀ p : Finance.EconomicRisk.EutblMorpho.Position,
      0 ≤ p.markedCollateral → p.debt ≤ p.borrowLimit →
      p.lltv ≤ p.recovery → p.shortfall ≤ 0⟩,
  ⟨"eutbl-morpho/five-to-one-loss-boundary",
    ∀ collateral recovery : ℝ,
      0 < collateral → recovery < 79 / 100 →
        let p := Finance.EconomicRisk.EutblMorpho.Position.atLimit
          collateral (965 / 1000) recovery
        5 * p.borrowerCapitalAtLimit < p.shortfall⟩,
  ⟨"eursafo-morpho/five-to-one-loss-boundary",
    ∀ collateral recovery : ℝ,
      0 < collateral → recovery < 67 / 100 →
        let p := Finance.EconomicRisk.EutblMorpho.Position.atLimit
          collateral (945 / 1000) recovery
        5 * p.borrowerCapitalAtLimit < p.shortfall⟩,
  ⟨"eutbl-morpho/paused-token-blocks-seizure",
    ∀ senderApproved receiverApproved : Bool,
      Finance.EconomicRisk.EutblMorpho.seizureReachable
        false senderApproved receiverApproved = false⟩,
  ⟨"eutbl-morpho/unapproved-receiver-blocks-seizure",
    ∀ unpaused senderApproved : Bool,
      Finance.EconomicRisk.EutblMorpho.seizureReachable
        unpaused senderApproved false = false⟩,
  ⟨"eutbl-morpho/concrete-25-percent-impairment-witness",
    Finance.EconomicRisk.EutblMorpho.TwentyFivePercentImpairmentWitness⟩,
  ⟨"eursafo-morpho/concrete-50-percent-impairment-witness",
    Finance.EconomicRisk.EutblMorpho.EurSafoFiftyPercentImpairmentWitness⟩]

abbrev eutblMorphoBundle : Bundle 1 :=
  ⟨model, eutblMorphoRequirements, by simp [eutblMorphoRequirements], by decide⟩

theorem eutblMorphoCertificate : Certificate eutblMorphoBundle := by
  apply certify_cons Finance.EconomicRisk.EutblMorpho.stored_nav_is_recovery_invariant
  apply certify_cons Finance.EconomicRisk.EutblMorpho.recovery_below_lltv_creates_hidden_shortfall
  apply certify_cons Finance.EconomicRisk.EutblMorpho.lltv_buffer_prevents_shortfall
  apply certify_cons Finance.EconomicRisk.EutblMorpho.five_to_one_loss_boundary
  apply certify_cons Finance.EconomicRisk.EutblMorpho.eurSafo_five_to_one_loss_boundary
  apply certify_cons Finance.EconomicRisk.EutblMorpho.paused_token_blocks_seizure
  apply certify_cons Finance.EconomicRisk.EutblMorpho.unapproved_receiver_blocks_seizure
  apply certify_cons Finance.EconomicRisk.EutblMorpho.twenty_five_percent_impairment_witness
  apply certify_cons Finance.EconomicRisk.EutblMorpho.eurSafo_fifty_percent_impairment_witness
  exact certify_nil

def ynrwaxEulerRequirements : List (Requirement model) := [
  ⟨"ynrwax-euler/accounting-oracle-can-hide-recovery-insolvency",
    ∀ oraclePrice recoveryPrice liquidationLtv collateral : ℝ,
      0 < collateral → recoveryPrice < liquidationLtv * oraclePrice →
        let p : Finance.EconomicRisk.YnrwaxEuler.Position :=
          ⟨oraclePrice, recoveryPrice, liquidationLtv, liquidationLtv, 0,
            collateral, liquidationLtv * collateral * oraclePrice⟩
        ¬ p.liquidationLimit < p.debt ∧ 0 < p.shortfall⟩,
  ⟨"ynrwax-euler/acquisition-profit-equals-lender-shortfall",
    ∀ p : Finance.EconomicRisk.YnrwaxEuler.Position, p.debt = p.borrowLimit →
      p.discountAcquisitionProfit = p.shortfall⟩,
  ⟨"ynrwax-euler/discounted-acquisition-is-profitable",
    ∀ p : Finance.EconomicRisk.YnrwaxEuler.Position,
      0 < p.collateral → p.recoveryPrice < p.borrowLtv * p.oraclePrice →
        0 < p.discountAcquisitionProfit⟩,
  ⟨"ynrwax-euler/liquidation-is-unprofitable-below-discounted-oracle",
    ∀ p : Finance.EconomicRisk.YnrwaxEuler.Position,
      0 < p.debt → 0 < p.oraclePrice → p.maxDiscount < 1 →
      p.recoveryPrice < (1 - p.maxDiscount) * p.oraclePrice →
        p.liquidatorProfit < 0⟩,
  ⟨"ynrwax-euler/current-price-witness",
    Finance.EconomicRisk.YnrwaxEuler.CurrentPriceWitness⟩]

abbrev ynrwaxEulerBundle : Bundle 1 :=
  ⟨model, ynrwaxEulerRequirements, by simp [ynrwaxEulerRequirements], by decide⟩

theorem ynrwaxEulerCertificate : Certificate ynrwaxEulerBundle := by
  apply certify_cons Finance.EconomicRisk.YnrwaxEuler.hidden_insolvency_at_liquidation_limit
  apply certify_cons Finance.EconomicRisk.YnrwaxEuler.acquisition_profit_equals_lender_shortfall_at_limit
  apply certify_cons Finance.EconomicRisk.YnrwaxEuler.discounted_acquisition_is_profitable
  apply certify_cons Finance.EconomicRisk.YnrwaxEuler.liquidation_unprofitable_below_discounted_oracle
  apply certify_cons Finance.EconomicRisk.YnrwaxEuler.current_price_witness
  exact certify_nil

def susdvMorphoRequirements : List (Requirement model) := [
  ⟨"susdv-morpho/reported-price-is-recovery-invariant",
    ∀ (p : Finance.EconomicRisk.SusdvMorpho.Position) (r₁ r₂ : ℝ),
      ({p with recoveryPrice := r₁} : Finance.EconomicRisk.SusdvMorpho.Position).oracleValue =
        ({p with recoveryPrice := r₂} : Finance.EconomicRisk.SusdvMorpho.Position).oracleValue⟩,
  ⟨"susdv-morpho/hidden-shortfall-at-reported-limit",
    ∀ p : Finance.EconomicRisk.SusdvMorpho.Position,
      p.debt = p.borrowLimit → p.recoveryValue < p.lltv * p.oracleValue →
        p.debt ≤ p.borrowLimit ∧ 0 < p.shortfall⟩,
  ⟨"susdv-morpho/additional-draw-increases-shortfall-one-for-one",
    ∀ (p : Finance.EconomicRisk.SusdvMorpho.Position) (draw : ℝ),
      p.shortfallAfterDraw draw - p.shortfall = draw⟩,
  ⟨"susdv-morpho/allocation-loss-witness",
    Finance.EconomicRisk.SusdvMorpho.AllocationLossWitness⟩]

abbrev susdvMorphoBundle : Bundle 1 :=
  ⟨model, susdvMorphoRequirements, by simp [susdvMorphoRequirements], by decide⟩

theorem susdvMorphoCertificate : Certificate susdvMorphoBundle := by
  apply certify_cons Finance.EconomicRisk.SusdvMorpho.reported_price_is_recovery_invariant
  apply certify_cons Finance.EconomicRisk.SusdvMorpho.hidden_shortfall_at_reported_limit
  apply certify_cons Finance.EconomicRisk.SusdvMorpho.additional_draw_increases_shortfall_one_for_one
  apply certify_cons Finance.EconomicRisk.SusdvMorpho.allocation_loss_witness
  exact certify_nil

end Dovetail.Examples.EconomicRisks
