import Dovetail.Examples.Stablecoin
import Dovetail.Protocol.AuditBackend

namespace StablecoinRegressions
open Dovetail Finance.Stablecoin Protocol

def funds : Fin 2 → ℕ := ![10, 20]
def deposits : List (Reserve.Request 2) := [.mint 0 10, .mint 1 20]
def funded := Reserve.runRequests (Reserve.initial funds) deposits

theorem nonvacuous_issuance : funded.reserve = 30 ∧ funded.coins 0 = 10 ∧ funded.coins 1 = 20 := by
  decide

theorem full_run_both_orders :
    (Reserve.drain [0, 1] funded).cash = funds ∧
    (Reserve.drain [1, 0] funded).cash = funds ∧
    (Reserve.drain [0, 1] funded).reserve = 0 ∧
    Reserve.total (Reserve.drain [0, 1] funded).coins = 0 := by
  decide

theorem transfer_then_full_run :
    let s := (Reserve.transfer funded 0 1 10).1
    let settled := Reserve.drain [1, 0] s
    settled.cash 0 = 0 ∧ settled.cash 1 = 30 ∧ settled.reserve = 0 := by decide

theorem self_transfer_preserves :
    (Reserve.transfer funded 0 0 10).1.coins = funded.coins := by decide

theorem unfunded_mint_rejected :
    (Reserve.mint (Reserve.initial funds) 0 11).2 = false := by decide

theorem surplus_cannot_spend_backing : (Reserve.surplus funded 0 1).2 = false := by decide

theorem double_redemption_rejected :
    (Reserve.redeem (Reserve.redeem funded 0 10).1 0 10).2 = false := by decide

/-- Removing funded admission produces actual insolvency; the theorem is not
merely an accounting identity true of any implementation. -/
def unbacked : Reserve.State 2 := { Reserve.initial funds with coins := ![1, 0] }
theorem unbacked_mint_breaks_safety : ¬ Reserve.Solvent unbacked ∧
    (Reserve.redeem unbacked 0 1).2 = false := by
  norm_num [Reserve.Solvent, Reserve.total, unbacked, Reserve.initial, Reserve.redeem,
    Fin.sum_univ_two]

/-- Reserve theft/default lies outside the verified handler and defeats par.
This records the custody premise rather than silently excluding its consequence. -/
def custodyLoss : Reserve.State 2 := { funded with reserve := 0 }
theorem custody_loss_breaks_redemption : ¬ Reserve.Solvent custodyLoss ∧
    (Reserve.redeem custodyLoss 0 10).2 = false := by
  norm_num [Reserve.Solvent, Reserve.total, custodyLoss, funded, Reserve.runRequests,
    deposits, Reserve.initial, Reserve.handle, Reserve.mint, funds, Reserve.redeem,
    Fin.sum_univ_two]

theorem actual_reserve_DSL :
    (Program.requests deposits).run (Reserve.service funds) = PMF.pure (funded, ()) := by
  change PMF.bind (PMF.pure (Reserve.initial funds)) _ = _
  rw [PMF.pure_bind]
  exact Program.eval_requests (I := Reserve.api 2) (Reserve.initial funds)
    Reserve.handle deposits (Reserve.initial funds)

theorem endogenous_nonvacuous :
    let cs : List Endogenous.Request := [.issue 2, .demand 2, .redeem 1 4, .redeem 1 100]
    Endogenous.AdmissibleTrace cs (Endogenous.initial 3) ∧
    (Endogenous.execute cs (Endogenous.initial 3)).paid = 2 ∧
    (Endogenous.execute cs (Endogenous.initial 3)).claims = 0 ∧
    (Endogenous.execute cs (Endogenous.initial 3)).equityIssued = 104 := by
  norm_num [Endogenous.AdmissibleTrace, Endogenous.Admissible, Endogenous.execute,
    Endogenous.initial, Endogenous.handle]

theorem endogenous_failure_is_executed :
    (Program.requests (I := Endogenous.api) [.issue 1, .demand 0, .redeem 1 1]).run (Endogenous.service 1) =
      PMF.pure (⟨1, 0, 0, 0⟩, ()) := by
  rw [Endogenous.requests_run]
  rfl

theorem undercollateralization_fails : ¬ Collateral.RobustlyCovered 1 (9 / 10) 1 0 := by
  rw [Collateral.robust_iff (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  norm_num

theorem partial_backing_settles :
    let s : Collateral.Liquidation := ⟨100, 70, 30, 0⟩
    (s.settle 100).1.reserve = 0 ∧ (s.settle 100).1.buyers = 0 ∧
    (s.settle 100).1.paid = 100 ∧ (s.settle 100).1.Valid := by
  norm_num [Collateral.Liquidation.settle, Collateral.Liquidation.Valid]

theorem finite_slippage_without_zero_demand :
    Run.start.market.Valid ∧ Run.start.market.spot = 1 ∧
    Run.earlyCash = 1 / 2 ∧ Run.lateCash = 1 / 3 ∧ Run.Crash := by
  exact ⟨Run.start_valid.2.2.1, by norm_num [Run.start, Terra.Pool.spot],
    Run.cash_values.1, Run.cash_values.2.1, Run.crash⟩

theorem run_incentive_boundary : (Run.game (1 / 6)).Nash Run.allWait :=
  Run.waiting_equilibrium (by norm_num)

theorem market_price_needs_extra_premise : ¬ Collateral.NoArbitrage (1 / 2) 0 := by
  norm_num [Collateral.NoArbitrage]

end StablecoinRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut count : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `StablecoinRegressions && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, next) => state := next
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected stablecoin regression axiom {ax} in {name}"
      count := count + 1
  logInfo m!"Stablecoin regression dependency check passed for {count} safe declarations."
