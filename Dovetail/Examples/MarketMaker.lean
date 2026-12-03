import Dovetail.Finance.MarketMaker.Oracle
import Dovetail.Finance.MarketMaker.Rounding
import Dovetail.Finance.MarketMaker.RoundedIncentives
import Dovetail.OperationalContext
import Dovetail.Protocol.Verification

/-! Certificate for the constant-product market maker as a component.

The reference arena executes requests against the handler, starting from the
concrete market used in the ordering results. The requirements are the general
theorems, each with its own quantifiers: the invariant after every client
program, the incentive bounds at an external price, the ordering game, and the
composition with a lender. Concrete instances show that the bounds are not
vacuous and where they stop.

The arena and the results above are for exact rational arithmetic. The last
group of requirements is about a second handler for the same calls, which
accepts whole amounts and rounds every division against the caller: it keeps
the same invariant after every client program, the ordering and composition
results hold for it with the same bounds, the exhibited strategies still pay on
the same instances, and rounding the other way is unsafe. Nothing is claimed
about more than one pool or about how an external price forms. -/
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
  "A constant-product pool of two tokens with a proportional fee, and a ledger of account balances and shares, in exact rational arithmetic. Every call is atomic and names the account it acts for; authentication of that account is assumed. A client sees only replies. The reference arena executes requests against the handler from a pool of 1000 of each token with a fee of three parts in a thousand. General requirements quantify over their own fees, ledgers, client programs and strategies. Where a requirement mentions an external price, that price is a parameter. The requirements about rounding concern a second handler for the same calls, which accepts whole amounts and rounds every division against the caller; the arena runs the exact one. Several pools and the formation of the external price are outside the model."⟩

/-- The starting state of the slack market satisfies the invariant, with the token totals, the
share accounting and the floor on the product per share squared read off that state. -/
theorem start_sound : Sound (slack.start.pool.first + ∑ i, slack.start.first i)
    (slack.start.pool.second + ∑ i, slack.start.second i)
    (slack.start.pool.shares - ∑ i, slack.start.stake i) slack.start.pool.perShare slack.start :=
  sound_initial slack.start slack_proper.pool
    (fun i => ⟨(slack_proper.holdings i).1, (slack_proper.holdings i).2.1,
      le_of_eq (slack_proper.holdings i).2.2.symm⟩)

/-- In the market maker's arena, whatever the types, the invariant with the constants of the
starting state is an invariant of play. -/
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
      ¬ spotVenue.Conservative 1⟩,
  ⟨"rounding/a-swap-that-pays-no-more-than-the-exact-output-keeps-the-invariant",
    ∀ (k : ℕ) (r T1 T2 L F : ℚ) (s : Ledger k) (who : Fin k) (a o : ℚ), 0 ≤ r → r ≤ 1 →
      Sound T1 T2 L F s → 0 ≤ a → a ≤ s.first who → 0 ≤ o →
      o ≤ output r s.pool.first s.pool.second a → Sound T1 T2 L F (s.payFirst who a o)⟩,
  ⟨"rounding/a-deposit-or-withdrawal-that-favours-the-pool-keeps-the-invariant",
    ∀ (k : ℕ) (T1 T2 L F : ℚ) (s : Ledger k) (who : Fin k), Sound T1 T2 L F s →
      (∀ d e q : ℚ, 0 ≤ d → d ≤ s.first who → d * s.pool.second / s.pool.first ≤ e →
        e ≤ s.second who → 0 ≤ q → q ≤ d * s.pool.shares / s.pool.first →
        Sound T1 T2 L F (s.addPaying who d e q)) ∧
      (∀ q u v : ℚ, 0 ≤ q → q ≤ s.stake who → q < s.pool.shares → 0 ≤ u →
        u ≤ q * s.pool.first / s.pool.shares → 0 ≤ v →
        v ≤ q * s.pool.second / s.pool.shares →
        Sound T1 T2 L F (s.removePaying who q u v))⟩,
  ⟨"rounding/invariant-after-every-client-program-of-the-rounding-pool",
    ∀ (k : ℕ) (r T1 T2 L F : ℚ), 0 ≤ r → r ≤ 1 → ∀ (initial : Ledger k),
      Sound T1 T2 L F initial → ∀ (X : Type) (client : Program (api k) X),
        ∀ out ∈ (client.run (roundedService r initial)).support, Sound T1 T2 L F out.1⟩,
  ⟨"rounding/every-amount-stays-a-whole-number",
    ∀ (k : ℕ) (r : ℚ) (initial : Ledger k), Whole initial →
      ∀ (X : Type) (client : Program (api k) X),
        ∀ out ∈ (client.run (roundedService r initial)).support, Whole out.1⟩,
  ⟨"rounding/no-free-extraction-from-the-rounding-pool",
    ∀ (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 → ∀ (initial : Ledger k), initial.pool.Valid →
      (∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i) →
      ∀ (X : Type) (client : Program (api k) X),
        ∀ out ∈ (client.run (roundedService r initial)).support,
          out.1.pool.shares = initial.pool.shares →
          ¬ (out.1.pool.first ≤ initial.pool.first ∧ out.1.pool.second ≤ initial.pool.second ∧
            (out.1.pool.first < initial.pool.first ∨
              out.1.pool.second < initial.pool.second))⟩,
  ⟨"rounding/no-trade-pays-at-an-aligned-price-against-the-rounding-pool",
    ∀ (k : ℕ) (r price : ℚ), 0 ≤ r → r ≤ 1 → ∀ (initial : Ledger k), initial.pool.Valid →
      (∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i) →
      ∑ i, initial.stake i ≤ initial.pool.shares →
      price * initial.pool.first = initial.pool.second →
      ∀ (X : Type) (client : Program (api k) X),
        ∀ out ∈ (client.run (roundedService r initial)).support,
          out.1.wealth price ≤ initial.wealth price⟩,
  ⟨"rounding/the-rounded-output-is-the-quotient-of-whole-numbers",
    ∀ n d x y a : ℕ, 0 < d →
      floorOut ((n : ℚ) / d) x y a = ((n * a * y / (d * x + n * a) : ℕ) : ℚ)⟩,
  ⟨"rounding/a-swap-returns-no-more-than-the-exact-pool-and-less-by-under-one-unit",
    ∀ (k : ℕ) (r : ℚ) (s : Ledger k), 0 ≤ r → s.pool.Valid → ∀ (who : Fin k) (a m : ℚ),
      (s.tryRoundedFirst r who a m).2 ≤ (s.trySwapFirst r who a m).2 ∧
        (s.tryRoundedSecond r who a m).2 ≤ (s.trySwapSecond r who a m).2 ∧
        output r s.pool.first s.pool.second a < floorOut r s.pool.first s.pool.second a + 1⟩,
  ⟨"rounding/stated-minimum-honoured-by-the-rounding-swap",
    ∀ (k : ℕ) (r : ℚ) (s : Ledger k) (who : Fin k) (a m : ℚ),
      (m ≤ (s.tryRoundedFirst r who a m).2 ∨ (s.tryRoundedFirst r who a m).1 = s) ∧
        (m ≤ (s.tryRoundedSecond r who a m).2 ∨ (s.tryRoundedSecond r who a m).1 = s)⟩,
  ⟨"boundary/without-a-fee-any-overpayment-lowers-the-product",
    ∀ x y a o : ℚ, 0 < x → 0 ≤ a → output 1 x y a < o → (x + a) * (y - o) < x * y⟩,
  ⟨"boundary/rounding-up-lets-a-round-trip-take-tokens-for-nothing",
    ∃ paid back : ℚ,
      output 1 10 3 1 ≤ paid ∧ paid < output 1 10 3 1 + 1 ∧
      output 1 (3 - paid) (10 + 1) paid ≤ back ∧
      back < output 1 (3 - paid) (10 + 1) paid + 1 ∧
      3 - paid + paid = 3 ∧ 10 + 1 - back = 7⟩,
  ⟨"boundary/a-swap-worth-less-than-one-unit-returns-nothing",
    floorOut (997 / 1000) 1000 500 1 = 0 ∧
      ∀ r x y a : ℚ, output r x y a < 1 → floorOut r x y a = 0⟩,
  ⟨"rounding/script-outcome-is-a-client-program-run-of-the-rounding-pool",
    ∀ (k : ℕ) (r : ℚ) (initial : Ledger k) (calls : List (Request k)),
      (Program.requests (I := api k) calls).run (roundedService r initial) =
        PMF.pure (roundedPlay r calls initial, ())⟩,
  ⟨"rounding/trader-loses-at-most-its-tolerance-against-the-rounding-pool",
    ∀ (M : Market) (σ : List Move × List Move), M.minimum ≤ M.price * M.amount →
      worth M.price M.start 0 - (M.price * M.amount - M.minimum) ≤
        worth M.price (M.roundedOutcome σ) 0⟩,
  ⟨"rounding/doing-nothing-is-an-equilibrium-up-to-the-tolerance-against-the-rounding-pool",
    ∀ M : Market, M.Proper →
      M.roundedGame.EpsilonNash (((M.price * M.amount - M.minimum : ℚ)) : ℝ) M.roundedIdle⟩,
  ⟨"rounding/the-sandwich-still-pays-when-slack-and-loses-when-tight",
    0 < slack.roundedProfit sandwich ∧
      (slack.roundedOutcome sandwich).second 0 < (slack.roundedOutcome ([], [])).second 0 ∧
      ¬ slack.roundedGame.Nash slack.roundedIdle ∧ tight.roundedProfit sandwich < 0⟩,
  ⟨"rounding/conservative-oracle-leaves-no-profitable-sequence-over-the-rounding-pool",
    ∀ (V : Venue) (start : Ledger 2) (price : ℚ), V.Safe start price →
      ∀ acts : List Act, worth price (V.roundedRun acts start) 0 ≤ worth price start 0⟩,
  ⟨"rounding/spot-price-oracle-is-still-exploitable-over-the-rounding-pool",
    worth 1 bank 0 < worth 1 (spotVenue.roundedRun attack bank) 0 ∧
      worth 1 (spotVenue.roundedRun attack bank) 1 < worth 1 bank 1⟩]

abbrev bundle : Bundle 1 := ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

/-- Every named requirement of the market maker bundle holds for its model. -/
theorem certificate : Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact fun _ _ _ _ _ _ _ _ _ _ hr0 hr1 h ha afford ho within =>
      Ledger.payFirst_sound hr0 hr1 h ha afford ho within
  · exact fun _ _ _ _ _ _ _ h =>
      ⟨fun _ _ _ hd afford matching funded hq within =>
          Ledger.addPaying_sound h hd afford matching funded hq within,
        fun _ _ _ hq held part hu firstWithin hv secondWithin =>
          Ledger.removePaying_sound h hq held part hu firstWithin hv secondWithin⟩
  · exact fun _ _ _ _ _ _ hr0 hr1 initial h0 _ client =>
      every_client_rounded_sound hr0 hr1 initial h0 client
  · exact fun _ r initial w0 _ client => every_client_rounded_whole r initial w0 client
  · exact fun _ _ hr0 hr1 initial valid holdings _ client =>
      every_client_rounded_no_free_extraction hr0 hr1 initial valid holdings client
  · exact fun _ _ _ hr0 hr1 initial valid holdings locked aligned _ client =>
      every_client_rounded_wealth hr0 hr1 initial valid holdings locked aligned client
  · exact fun n d x y a hd => floorOut_formula n d x y a hd
  · exact fun _ r s hr valid who a m =>
      ⟨Ledger.tryRoundedFirst_le hr valid who a m, Ledger.tryRoundedSecond_le hr valid who a m,
        output_lt_floorOut_add_one _ _ _ _⟩
  · exact fun _ r s who a m =>
      ⟨Ledger.tryRoundedFirst_minimum r s who a m, Ledger.tryRoundedSecond_minimum r s who a m⟩
  · exact fun _ _ _ _ hx ha over => overpay_lowers_product hx ha over
  · exact rounding_up_extracts
  · exact ⟨dust_swap, fun _ _ _ _ small => floorOut_eq_zero small⟩
  · exact fun _ r initial calls => run_roundedScript r initial calls
  · exact Market.rounded_trader_floor
  · exact Market.rounded_idle_epsilon_nash
  · exact ⟨rounded_sandwich_profitable, rounded_sandwich_hurts_trader, rounded_idle_not_nash,
      rounded_tight_sandwich_loses.1⟩
  · exact Venue.rounded_attacker_bound
  · exact ⟨rounded_oracle_attack, rounded_oracle_attack_cost⟩

end Dovetail.Examples.MarketMaker
