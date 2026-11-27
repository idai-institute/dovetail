import Dovetail.Finance.MarketMaker.Oracle
import Dovetail.OperationalContext
import Dovetail.Protocol.Verification

/-! Certificate for the constant-product market maker as a component.

The reference arena executes requests against the handler, starting from the
concrete market used in the ordering results. The requirements are the general
theorems, each with its own quantifiers: the invariant after every client
program, the incentive bounds at an external price, the ordering game, and the
composition with a lender. Concrete instances show that the bounds are not
vacuous and where they stop. Arithmetic is exact and rational; nothing is
claimed about a pool that rounds, about more than one pool, or about how an
external price forms. -/
noncomputable section
namespace Dovetail.Examples.MarketMaker
open Finance.MarketMaker Protocol Verification
open scoped BigOperators
set_option maxRecDepth 8192

/-- The reference arena: one participant submits requests to the handler. -/
abbrev arena : Arena 1 where
  State := Ledger 2
  Event := Unit
  Action _ := Request 2
  EnvAction := Unit
  PrivateType _ := Unit
  View _ := Unit
  EnvView := Unit
  initial _ := PMF.pure slack.start
  step s _ a := PMF.pure ((handle slack.keep (a 0) s).1, [])
  observe _ _ := ()
  envObserve _ := ()

def context : OperationalContext arena where
  prior := PMF.pure (fun _ => ())
  environments := Set.univ
  environments_nonempty := ⟨fun _ => PMF.pure (), Set.mem_univ _⟩
  horizon := 3
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev model : Model 1 := ⟨arena, context, fun _ _ _ => PMF.pure .reserves,
  "A constant-product pool of two tokens with a proportional fee, and a ledger of account balances and shares, in exact rational arithmetic. Every call is atomic and names the account it acts for; authentication of that account is assumed. A client sees only replies. The reference arena executes requests against the handler from a pool of 1000 of each token with a fee of three parts in a thousand. General requirements quantify over their own fees, ledgers, client programs and strategies. Where a requirement mentions an external price, that price is a parameter. Rounding, several pools, and the formation of the external price are outside the model."⟩

theorem start_sound : Sound (slack.start.pool.first + ∑ i, slack.start.first i)
    (slack.start.pool.second + ∑ i, slack.start.second i)
    (slack.start.pool.shares - ∑ i, slack.start.stake i) slack.start.pool.perShare slack.start :=
  sound_initial slack.start slack_proper.pool
    (fun i => ⟨(slack_proper.holdings i).1, (slack_proper.holdings i).2.1,
      le_of_eq (slack_proper.holdings i).2.2.symm⟩)

theorem arena_invariant (θ : arena.Types) :
    arena.Invariant θ (Sound (slack.start.pool.first + ∑ i, slack.start.first i)
      (slack.start.pool.second + ∑ i, slack.start.second i)
      (slack.start.pool.shares - ∑ i, slack.start.stake i) slack.start.pool.perShare) := by
  constructor
  · intro s hs
    have eq : s = slack.start := (PMF.mem_support_pure_iff _ _).mp hs
    rw [eq]
    exact start_sound
  · intro s t valid possible
    obtain ⟨e, actions, events, h⟩ := possible
    have eq : (t, events) = ((handle slack.keep (actions 0) s).1, []) :=
      (PMF.mem_support_pure_iff _ _).mp h
    rw [show t = (handle slack.keep (actions 0) s).1 from congrArg Prod.fst eq]
    exact handle_sound slack_proper.keep_nonneg slack_proper.keep_le_one (actions 0) s valid

def requirements : List (Requirement model) := [
  ⟨"semantics/arena-keeps-the-invariant-for-every-profile",
    ∀ (θ : arena.Types) (σ : arena.Profile) (η : arena.Environment) (t : ℕ),
      ∀ h ∈ (arena.run θ σ η t).support,
        Sound (slack.start.pool.first + ∑ i, slack.start.first i)
          (slack.start.pool.second + ∑ i, slack.start.second i)
          (slack.start.pool.shares - ∑ i, slack.start.stake i) slack.start.pool.perShare
          (History.current h)⟩,
  ⟨"semantics/script-outcome-is-a-client-program-run",
    ∀ (k : ℕ) (r : ℚ) (initial : Ledger k) (calls : List (Request k)),
      (Program.requests (I := api k) calls).run (service r initial) =
        PMF.pure (play r calls initial, ())⟩,
  ⟨"safety/invariant-after-every-client-program",
    ∀ (k : ℕ) (r T1 T2 L F : ℚ), 0 ≤ r → r ≤ 1 → ∀ (initial : Ledger k),
      Sound T1 T2 L F initial → ∀ (X : Type) (client : Program (api k) X),
        ∀ out ∈ (client.run (service r initial)).support, Sound T1 T2 L F out.1⟩,
  ⟨"safety/stated-minimum-honoured-in-every-state",
    ∀ (k : ℕ) (r : ℚ) (s : Ledger k) (who : Fin k) (a m : ℚ),
      (m ≤ (handle r (.swapFirst who a m) s).2 ∨ (handle r (.swapFirst who a m) s).1 = s) ∧
      (m ≤ (handle r (.swapSecond who a m) s).2 ∨ (handle r (.swapSecond who a m) s).1 = s)⟩,
  ⟨"safety/no-free-extraction-after-every-client-program",
    ∀ (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → ∀ (initial : Ledger k), initial.pool.Valid →
      (∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i) →
      ∀ (X : Type) (client : Program (api k) X),
        ∀ out ∈ (client.run (service r initial)).support,
          out.1.pool.shares = initial.pool.shares →
          ¬ (out.1.pool.first ≤ initial.pool.first ∧ out.1.pool.second ≤ initial.pool.second ∧
            (out.1.pool.first < initial.pool.first ∨
              out.1.pool.second < initial.pool.second))⟩,
  ⟨"pool/product-never-falls-under-a-swap",
    ∀ r x y a : ℚ, 0 ≤ r → r ≤ 1 → 0 < x → 0 ≤ y → 0 ≤ a →
      x * y ≤ (x + a) * (y - output r x y a)⟩,
  ⟨"pool/round-trip-returns-no-more-than-was-put-in",
    ∀ (r : ℚ) (p : Pool) (a : ℚ), 0 ≤ r → r ≤ 1 → p.Valid → 0 ≤ a →
      output r (p.sellFirst r a).second (p.sellFirst r a).first
        (output r p.first p.second a) ≤ a⟩,
  ⟨"incentive/no-trade-pays-at-an-aligned-price-for-every-client-program",
    ∀ (k : ℕ) (r price : ℚ), 0 ≤ r → r ≤ 1 → ∀ (initial : Ledger k), initial.pool.Valid →
      (∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i) →
      ∑ i, initial.stake i ≤ initial.pool.shares →
      price * initial.pool.first = initial.pool.second →
      ∀ (X : Type) (client : Program (api k) X),
        ∀ out ∈ (client.run (service r initial)).support,
          out.1.wealth price ≤ initial.wealth price⟩,
  ⟨"incentive/liquidity-provider-loses-to-arbitrage",
    ∀ (price : ℚ) (start now : Pool), start.Valid → now.Valid →
      price * now.first = now.second → now.first * now.second ≤ start.first * start.second →
      price * now.first + now.second ≤ price * start.first + start.second⟩,
  ⟨"ordering/trader-loses-at-most-its-tolerance",
    ∀ (M : Market) (σ : List Move × List Move), M.minimum ≤ M.price * M.amount →
      worth M.price M.start 0 - (M.price * M.amount - M.minimum) ≤
        worth M.price (M.outcome σ) 0⟩,
  ⟨"ordering/calls-after-the-trader-do-not-affect-it",
    ∀ (M : Market) (front back : List Move),
      (M.outcome (front, back)).first 0 = (M.outcome (front, [])).first 0 ∧
        (M.outcome (front, back)).second 0 = (M.outcome (front, [])).second 0⟩,
  ⟨"ordering/doing-nothing-is-an-equilibrium-up-to-the-tolerance",
    ∀ M : Market, M.Proper →
      M.game.EpsilonNash (((M.price * M.amount - M.minimum : ℚ)) : ℝ) M.idle⟩,
  ⟨"ordering/sandwich-pays-when-the-minimum-is-slack",
    0 < slack.profit sandwich ∧
      (slack.outcome sandwich).second 0 < (slack.outcome ([], [])).second 0 ∧
      ¬ slack.game.Nash slack.idle⟩,
  ⟨"ordering/tight-minimum-defeats-the-sandwich",
    tight.profit sandwich < 0 ∧ (tight.outcome sandwich).first 0 = 100 ∧
      (tight.outcome sandwich).second 0 = 0⟩,
  ⟨"boundary/trading-afterwards-pays-without-harming-the-trader",
    0 < slack.profit backrun ∧
      (slack.outcome backrun).second 0 = (slack.outcome ([], [])).second 0⟩,
  ⟨"composition/pool-invariant-survives-every-step-with-a-lender",
    ∀ (V : Venue) (T1 T2 L F : ℚ), 0 ≤ V.keep → V.keep ≤ 1 → ∀ (acts : List Act)
      (s : Ledger 2), Sound T1 T2 L F s → Sound T1 T2 L F (V.run acts s)⟩,
  ⟨"composition/conservative-oracle-leaves-no-profitable-sequence",
    ∀ (V : Venue) (start : Ledger 2) (price : ℚ), V.Safe start price →
      ∀ acts : List Act, worth price (V.run acts start) 0 ≤ worth price start 0⟩,
  ⟨"composition/fixed-oracle-instance-resists-every-sequence",
    ∀ acts : List Act, worth 1 (fixedVenue.run acts bank) 0 ≤ worth 1 bank 0⟩,
  ⟨"boundary/spot-price-oracle-is-exploitable",
    worth 1 bank 0 < worth 1 (spotVenue.run attack bank) 0 ∧
      worth 1 (spotVenue.run attack bank) 1 < worth 1 bank 1 ∧
      ¬ spotVenue.Conservative 1⟩]

abbrev bundle : Bundle 1 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun θ σ η t => arena.run_invariant (arena_invariant θ) σ η t
  · exact fun _ r initial calls => run_script r initial calls
  · exact fun _ _ _ _ _ _ hr0 hr1 initial h0 _ client =>
      every_client_sound hr0 hr1 initial h0 client
  · exact fun _ r s who a m => ⟨swapFirst_minimum r s who a m, swapSecond_minimum r s who a m⟩
  · exact fun _ _ hr0 hr1 initial valid holdings _ client =>
      every_client_no_free_extraction hr0 hr1 initial valid holdings client
  · exact fun _ _ _ _ => product_le
  · exact fun _ _ _ => Pool.round_trip
  · exact fun _ _ _ hr0 hr1 initial valid holdings locked aligned _ client =>
      every_client_wealth hr0 hr1 initial valid holdings locked aligned client
  · exact fun _ _ _ => Pool.provider_loss
  · exact Market.trader_floor
  · exact Market.back_keeps_trader
  · exact Market.idle_epsilon_nash
  · exact ⟨sandwich_profitable, sandwich_hurts_trader, idle_not_nash⟩
  · exact tight_sandwich_loses
  · exact backrun_profitable
  · exact fun V _ _ _ _ hk0 hk1 acts s h => Venue.run_sound V hk0 hk1 acts s h
  · exact Venue.attacker_bound
  · exact fixed_venue_resists
  · exact ⟨oracle_attack, oracle_attack_cost, spot_not_conservative⟩

end Dovetail.Examples.MarketMaker
