import Dovetail.Finance.Stablecoin.Run
import Dovetail.Finance.Stablecoin.Reserve
import Dovetail.Finance.Stablecoin.Endogenous
import Dovetail.Finance.Stablecoin.Collateral
import Dovetail.Protocol.CertificateBuilders

/-! Stablecoin certificate: a rational Terra run, a sharp collateral frontier,
unconditional ledger solvency within the cash-reserve substrate, and explicitly
conditional endogenous redemption. The reference arena executes the reserve
handler; generic requirements have their own stated quantifiers and premises. -/
noncomputable section
namespace Dovetail.Examples.Stablecoin
open Finance.Stablecoin Protocol Verification

def cash : Fin 2 → ℕ := ![10, 20]

abbrev arena : Arena 1 where
  State := Reserve.State 2
  Event := Unit
  Action _ := Reserve.Request 2
  EnvAction := Unit
  PrivateType _ := Unit
  View _ := Reserve.State 2
  EnvView := Unit
  initial _ := PMF.pure (Reserve.initial cash)
  step s _ a := PMF.pure ((Reserve.handle (a 0) s).1, [])
  observe _ h := History.current h
  envObserve _ := ()

def context : OperationalContext arena where
  prior := PMF.pure (fun _ => ())
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (), Set.mem_univ _⟩
  horizon := 5
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev model : Model 1 := ⟨arena, context, fun _ _ _ => PMF.pure .restart,
  "Atomic durable integer cash reserve and account ledger, stable redeemable external numeraire, no custody loss or settlement censorship. The reference arena executes account requests. Separate Terra results assume external constant-product liquidity, fresh oracle, cash-linear holder utility and stated continuation benefit. Endogenous guarantees require executable equity demand; zero demand is an explicit failure. No historical replay, deployed smart contract, unconditional market peg or empirical calibration is claimed."⟩

theorem arena_safe : model.StateInvariant (Reserve.Valid (Reserve.total cash)) := by
  apply model.stateInvariant_of_invariant
  intro theta
  constructor
  · intro s hs
    have eq : s = Reserve.initial cash := (PMF.mem_support_pure_iff _ _).mp hs
    simpa [eq] using Reserve.initial_valid cash
  · intro s t valid possible
    obtain ⟨e, actions, events, h⟩ := possible
    have eq : (t, events) = ((Reserve.handle (actions 0) s).1, []) :=
      (PMF.mem_support_pure_iff _ _).mp h
    rw [show t = (Reserve.handle (actions 0) s).1 from congrArg Prod.fst eq]
    exact Reserve.handle_valid (actions 0) s valid

def requirements : List (Requirement model) := [
  ⟨"terra/fresh-oracle-redemption-shortfall", ∀ s : Terra.State, s.market.Valid →
    ∀ q : ℝ, 0 < q → Terra.cashOut s q s.market.spot 0 < q⟩,
  ⟨"terra/finite-liquidity-bounds-arbitrary-sales", ∀ s : Terra.Pool, s.Valid →
    ∀ sales : List ℝ, (∀ q ∈ sales, 0 ≤ q) → (s.liquidate sales).2 < s.cash⟩,
  ⟨"terra/lower-oracle-increases-issuance", ∀ face low high : ℝ,
    0 < face → 0 < low → low < high → Terra.minted face high 0 < Terra.minted face low 0⟩,
  ⟨"terra/rational-run", ∀ carry : ℝ, carry < 1 / 12 → (Run.game carry).Nash Run.allExit⟩,
  ⟨"terra/unique-run-equilibrium", ∀ carry : ℝ, carry < 1 / 12 →
    ∀ actions, (Run.game carry).Nash actions → actions = Run.allExit⟩,
  ⟨"terra/executed-crash-witness", Run.runProgram.run Run.service = PMF.pure (Run.last, ()) ∧ Run.Crash⟩,
  ⟨"reserve/arbitrary-adaptive-client-solvency-and-conservation", ∀ n (X : Type)
    (funds : Fin n → ℕ) (client : Program (Reserve.api n) X),
    ∀ out ∈ (client.run (Reserve.service funds)).support, Reserve.Valid (Reserve.total funds) out.1⟩,
  ⟨"reserve/every-owned-redemption-pays-par", ∀ n (s : Reserve.State n), Reserve.Solvent s →
    ∀ i q, q ≤ s.coins i → (Reserve.redeem s i q).2 = true ∧
      (Reserve.redeem s i q).1.cash i = s.cash i + q ∧
      (Reserve.redeem s i q).1.coins i = s.coins i - q⟩,
  ⟨"reserve/full-run-any-covering-order", ∀ n budget (order : List (Fin n)) (s : Reserve.State n),
    Reserve.Valid budget s → (∀ i, i ∈ order) →
    Reserve.total (Reserve.drain order s).coins = 0 ∧ Reserve.CashConserved budget (Reserve.drain order s)⟩,
  ⟨"reserve/all-strategy-arena-safety", model.StateInvariant (Reserve.Valid (Reserve.total cash))⟩,
  ⟨"collateral/sharp-minimum", ∀ liabilities collateral retention support : ℝ,
    0 ≤ collateral → 0 < retention →
    (Collateral.RobustlyCovered liabilities collateral retention support ↔
      Collateral.minimumCollateral liabilities retention support ≤ collateral)⟩,
  ⟨"collateral/cash-needs-100-percent-without-buyers", ∀ liabilities collateral : ℝ,
    0 ≤ collateral → (Collateral.RobustlyCovered liabilities collateral 1 0 ↔ liabilities ≤ collateral)⟩,
  ⟨"collateral/constructive-full-liquidation", ∀ s : Collateral.Liquidation, s.Valid →
    (s.settle s.claims).2 = true ∧ (s.settle s.claims).1.claims = 0 ∧
    (s.settle s.claims).1.paid = s.paid + s.claims ∧ (s.settle s.claims).1.Valid⟩,
  ⟨"endogenous/conditional-no-default", ∀ cs s, Endogenous.Covered s → Endogenous.AdmissibleTrace cs s →
    ∀ q shares, q ≤ (Endogenous.execute cs s).claims → 0 < shares →
    (Endogenous.handle (.redeem q shares) (Endogenous.execute cs s)).2 = true ∧
    (Endogenous.handle (.redeem q shares) (Endogenous.execute cs s)).1.paid =
      (Endogenous.execute cs s).paid + q⟩,
  ⟨"boundary/endogenous-demand-collapse", let s := Endogenous.execute [.issue 1, .demand 0] (Endogenous.initial 1)
    s.claims = 1 ∧ ¬ Endogenous.Covered s ∧ (Endogenous.handle (.redeem 1 1) s).2 = false⟩,
  ⟨"boundary/arbitrary-collateral-loss", ∀ liabilities collateral : ℝ, 0 < liabilities → 0 ≤ collateral →
    ¬ Collateral.RobustlyCovered liabilities collateral 0 0⟩,
  ⟨"collateral/pool-derived-sharp-minimum", ∀ s : Terra.Pool, s.Valid →
    ∀ liabilities sold support : ℝ, 0 ≤ sold →
    (Collateral.PoolCovered s liabilities sold support ↔
      Collateral.minimumCollateral liabilities (Collateral.poolRetention s sold) support ≤
        s.spot * sold)⟩,
  ⟨"collateral/constant-retention-valid-range", ∀ s : Terra.Pool, s.Valid →
    ∀ r sold : ℝ, 0 ≤ sold →
    (r ≤ Collateral.poolRetention s sold ↔ r * sold ≤ (1 - r) * s.tokens)⟩,
  ⟨"boundary/constant-retention-overstates-pool-liquidation",
    Collateral.poolRetention Collateral.stressPool 50 = 2 / 3 ∧
    Collateral.RobustlyCovered 40 (Collateral.stressPool.spot * 50) (9 / 10) 0 ∧
    ¬ Collateral.PoolCovered Collateral.stressPool 40 50 0⟩,
  ⟨"price/band-rearrangement", ∀ price cost : ℝ, Collateral.PriceBand price cost →
    1 - cost ≤ price ∧ price ≤ 1 + cost⟩]

abbrev bundle : Bundle 1 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Certificate bundle := by
  apply certify_cons (fun s h q hq => Terra.redemption_shortfall s h hq)
  apply certify_cons (fun s h sales hn => s.liquidate_lt_cash h sales hn)
  apply certify_cons (fun _ _ _ => Terra.lower_oracle_mints_more)
  apply certify_cons (fun _ => Run.rational_run)
  apply certify_cons (fun _ => Run.unique_equilibrium)
  apply certify_cons (And.intro Run.runProgram_executes Run.crash)
  apply certify_cons (fun _ _ => Reserve.every_client_valid)
  apply certify_cons (fun _ => Reserve.redemption_available)
  apply certify_cons (fun _ _ => Reserve.full_run_settles)
  apply certify_cons arena_safe
  apply certify_cons (fun _ _ _ _ => Collateral.sharp_minimum)
  apply certify_cons (fun _ _ => Collateral.cash_requires_full_reserves)
  apply certify_cons Collateral.Liquidation.all_claims_paid
  apply certify_cons Endogenous.conditional_no_default
  apply certify_cons Endogenous.zero_demand_breaks_guarantee
  apply certify_cons (fun _ _ => Collateral.arbitrary_loss_impossible)
  apply certify_cons (fun s h _ _ _ hs => Collateral.pool_sharp_minimum s h hs)
  apply certify_cons (fun s h _ _ hs => Collateral.constant_retention_valid_iff s h hs)
  apply certify_cons Collateral.linear_frontier_fails_under_run
  apply certify_cons (fun _ _ => Collateral.peg_band)
  exact certify_nil

end Dovetail.Examples.Stablecoin
