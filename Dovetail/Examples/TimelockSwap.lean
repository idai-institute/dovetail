import Dovetail.Finance.Swap.Plans
import Dovetail.Finance.Swap.Frictions
import Dovetail.Finance.Swap.Contract
import Dovetail.Protocol.Verification

/-! Certificate for a hashed timelock swap with a moving price.

The certified model is the swap arena with an agreed rate of one hundred, no
collateral, a premium of a quarter for each party on the token it wants, and a
price that starts at one hundred and moves twice, up by a tenth or down by a
tenth with equal chance. Every final price is then in the range in which
completing is right for both parties. The requirements quantify over every
setting.

Safety: a conforming party never ends with neither token, against an arbitrary
counterparty, and tokens move only when the secret is shown. Incentives:
honest play is a Nash profile when every price path is in the range; it is not
when the initiator's option or the participant's option is in the money. The
collateral that keeps the initiator from walking away on every path is given
exactly.

Each decision in expectation: when a rise and a fall are both possible, honest
play is a Nash profile exactly when the initiator's premium on the lowest price
is at least the rate less the collateral and the expected price after a rise is
at most the participant's premium rate. A plan in which the players walk away
when it pays is a Nash profile whenever each of its decisions is right given
what is then known; its payoffs are exact, and a second instance has such a
plan where honest play is not an equilibrium.

Frictions, at the level of the payoffs and not of the arena: a cost of waiting
for tokens that return only at a timeout, and a pledge from the participant.

The contract as a component: the two locks as a service, with an invariant
that holds after every client program.

In the arena the initiator has already locked. Two price moves, ideal hashes
and deadlines, and no fees. -/
noncomputable section
namespace Dovetail.Examples.TimelockSwap
open Finance.Swap
open scoped BigOperators

def typicalTerms : Terms :=
  ⟨100, 0, 1 / 4, 1 / 4, by norm_num, le_refl 0, by norm_num, by norm_num⟩

def typicalMarket : Market :=
  ⟨100, 11 / 10, 9 / 10, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- The certified swap: every final price lies between 81 and 121, inside the
range from 80 to 125. -/
def typical : Setting := ⟨typicalTerms, typicalMarket⟩

theorem typical_lower : ∀ x, typical.terms.rate - typical.terms.collateral ≤
    (1 + typical.terms.initiatorPremium) * price typical.market x := by
  refine (collateral_covers_iff typical.market typical.terms).mpr ?_
  show (100 : ℝ) - (1 + 1 / 4) * (100 * (9 / 10) * (9 / 10)) ≤ 0
  norm_num

theorem typical_upper : ∀ x, price typical.market x ≤
    (1 + typical.terms.participantPremium) * typical.terms.rate := by
  refine (rate_covers_iff typical.market typical.terms).mpr ?_
  show (100 : ℝ) * (11 / 10) * (11 / 10) ≤ (1 + 1 / 4) * 100
  norm_num

def volatileMarket : Market :=
  ⟨100, 6 / 5, 4 / 5, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- A second swap, with the same terms and a price that moves by a fifth either
way. After two falls the price is sixty-four, below the range. -/
def volatile : Setting := ⟨typicalTerms, volatileMarket⟩

/-- The participant always locks; the initiator shows the secret unless the
price fell twice. -/
def cautious : Plan := ⟨fun _ => true, fun x => x.1 || x.2⟩

theorem volatile_initiator_right :
    InitiatorRight volatile.terms volatile.market cautious := by
  intro x _
  rcases x with ⟨first, second⟩
  cases first with
  | false =>
    cases second with
    | false =>
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      show (1 + 1 / 4 : ℝ) * (100 * (4 / 5) * (4 / 5)) ≤ 100 - 0
      norm_num
    | true =>
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      show (100 : ℝ) - 0 ≤ (1 + 1 / 4) * (100 * (4 / 5) * (6 / 5))
      norm_num
  | true =>
    cases second with
    | false =>
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      show (100 : ℝ) - 0 ≤ (1 + 1 / 4) * (100 * (6 / 5) * (4 / 5))
      norm_num
    | true =>
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      show (100 : ℝ) - 0 ≤ (1 + 1 / 4) * (100 * (6 / 5) * (6 / 5))
      norm_num

theorem volatile_participant_right :
    ParticipantRight volatile.terms volatile.market cautious := by
  intro rise
  cases rise with
  | false =>
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show (100 : ℝ) * (4 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) ≤
      1 / 2 * ((1 + 1 / 4) * 100) + (1 - 1 / 2) * (100 * (4 / 5) * (4 / 5) + 0)
    norm_num
  | true =>
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) ≤
      1 / 2 * ((1 + 1 / 4) * 100) + (1 - 1 / 2) * ((1 + 1 / 4) * 100)
    norm_num

theorem volatile_honest_fails (θ : (arena volatile).Types) :
    ¬ ((context volatile).game θ (environment volatile) (environment_mem volatile)).Nash
      (honest volatile) := by
  refine initiator_option_breaks volatile θ ?_ ?_
  · show (1 / 2 : ℝ) < 1
    norm_num
  · show (1 + 1 / 4 : ℝ) * (100 * (4 / 5) * (4 / 5)) < 100 - 0
    norm_num

theorem volatile_completion : completionChance volatile.market cautious = 3 / 4 := by
  show expect volatile.market
    (fun x => bif cautious.lock x.1 && cautious.reveal x then 1 else 0) = 3 / 4
  rw [expect_eq]
  show (1 / 2 : ℝ) * (1 / 2) * 1 + 1 / 2 * (1 - 1 / 2) * 1 + (1 - 1 / 2) * (1 / 2) * 1 +
    (1 - 1 / 2) * (1 - 1 / 2) * 0 = 3 / 4
  norm_num

abbrev model : Verification.Model 2 := ⟨arena typical, context typical, honest typical,
  "A hashed timelock swap between an initiator, who holds token a and wants token b, and a participant, who holds one unit of token b. They have agreed a rate. The initiator has locked its tokens, with any collateral, under the hash of a secret only it knows. The participant may lock its token under the same hash; the initiator may then show the secret, which takes the participant's token if it is locked; the participant may then use the secret to take the initiator's tokens. Whatever is still locked returns to its owner, and collateral goes to the participant if it locked and the secret was never shown. The price of token b moves twice, up or down by fixed factors with a fixed probability, and each party sees the price so far before it decides. Each party values the token it wants a fixed fraction above the market. Hashes cannot be inverted, transactions confirm before the deadlines, refunds are collected, and there are no fees and no discounting. The certified instance has a rate of one hundred, no collateral, premiums of a quarter and moves of a tenth with equal chance. Requirements that quantify over settings hold for every rate, collateral, premium and price behaviour."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"safety/conforming-initiator-never-ends-with-neither-token",
    ∀ (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile),
      (∀ sight : Sight, lockedIn sight = false → σ 0 (θ 0) sight = PMF.pure false) →
      ∀ h : (arena s).Hist, h ∈ ((arena s).run θ σ (environment s) 3).support →
        initiatorKeeps (outcomeOf (History.current h)) = true ∨
          initiatorGets (outcomeOf (History.current h)) = true⟩,
  ⟨"safety/conforming-participant-never-ends-with-neither-token",
    ∀ (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile),
      (∀ sight : Sight, roundIn sight = 2 → revealedIn sight = true →
        σ 1 (θ 1) sight = PMF.pure true) →
      ∀ h : (arena s).Hist, h ∈ ((arena s).run θ σ (environment s) 3).support →
        participantKeeps (outcomeOf (History.current h)) = true ∨
          participantGets (outcomeOf (History.current h)) = true⟩,
  ⟨"safety/tokens-move-only-when-the-secret-is-shown",
    ∀ o : Outcome, (initiatorGets o = true → o.revealed = true) ∧
      (participantGets o = true → o.revealed = true)⟩,
  ⟨"semantics/deterministic-rules-have-exact-payoffs",
    ∀ (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
      (move : Fin 2 → Sight → Bool), (∀ j, σ j = pureProfile s move j) → ∀ i : Fin 2,
      ((context s).game θ (environment s) (environment_mem s)).payoff σ i =
        expect s.market (fun x => worth s (play move x) i)⟩,
  ⟨"semantics/honest-play-completes-on-every-price-path",
    ∀ x : Moves, play honestMove x = (x, 3, true, true, true)⟩,
  ⟨"semantics/honest-payoffs",
    ∀ (s : Setting) (θ : (arena s).Types),
      ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) 0 =
          (1 + s.terms.initiatorPremium) *
            (s.market.start * drift s.market * drift s.market) ∧
        ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) 1 =
          (1 + s.terms.participantPremium) * s.terms.rate⟩,
  ⟨"incentive/the-two-thresholds",
    ∀ (t : Terms) (P : ℝ),
      (initiatorPayoff t P abandoned ≤ initiatorPayoff t P completed ↔
          t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P) ∧
        (participantPayoff t P declined ≤ participantPayoff t P completed ↔
          P ≤ (1 + t.participantPremium) * t.rate)⟩,
  ⟨"incentive/honest-play-is-nash-when-every-path-is-in-the-range",
    ∀ (s : Setting) (θ : (arena s).Types),
      (∀ x, s.terms.rate - s.terms.collateral ≤
        (1 + s.terms.initiatorPremium) * price s.market x) →
      (∀ x, price s.market x ≤ (1 + s.terms.participantPremium) * s.terms.rate) →
      ((context s).game θ (environment s) (environment_mem s)).Nash (honest s)⟩,
  ⟨"incentive/initiator-walks-away-when-the-lowest-price-is-below-the-range",
    ∀ (s : Setting) (θ : (arena s).Types), s.market.chance < 1 →
      (1 + s.terms.initiatorPremium) * (s.market.start * s.market.down * s.market.down) <
        s.terms.rate - s.terms.collateral →
      ¬ ((context s).game θ (environment s) (environment_mem s)).Nash (honest s)⟩,
  ⟨"incentive/participant-refuses-when-a-rise-makes-its-token-worth-more",
    ∀ (s : Setting) (θ : (arena s).Types), 0 < s.market.chance →
      (1 + s.terms.participantPremium) * s.terms.rate <
        s.market.start * s.market.up * drift s.market →
      ¬ ((context s).game θ (environment s) (environment_mem s)).Nash (honest s)⟩,
  ⟨"option/what-walking-away-is-worth-at-a-price",
    ∀ (t : Terms) (P : ℝ),
      max (initiatorPayoff t P completed) (initiatorPayoff t P abandoned) -
          initiatorPayoff t P completed =
        max (t.rate - t.collateral - (1 + t.initiatorPremium) * P) 0⟩,
  ⟨"collateral/covers-every-path-exactly-when-it-covers-the-lowest-price",
    ∀ (k : Market) (t : Terms),
      (∀ x, t.rate - t.collateral ≤ (1 + t.initiatorPremium) * price k x) ↔
        t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤ t.collateral⟩,
  ⟨"range/participant-never-regrets-exactly-when-its-rate-covers-the-highest-price",
    ∀ (k : Market) (t : Terms),
      (∀ x, price k x ≤ (1 + t.participantPremium) * t.rate) ↔
        k.start * k.up * k.up ≤ (1 + t.participantPremium) * t.rate⟩,
  ⟨"entry/participant-that-never-locks-holds-the-expected-price",
    ∀ (k : Market) (t : Terms),
      expect k (fun x => participantPayoff t (price k x) declined) =
        k.start * drift k * drift k⟩,
  ⟨"instance/certified-swap-honest-play-is-nash",
    ∀ θ : (arena typical).Types,
      ((context typical).game θ (environment typical) (environment_mem typical)).Nash
        (honest typical)⟩,
  ⟨"incentive/participant-bound-against-any-deterministic-initiator",
    ∀ (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
      (move : Fin 2 → Sight → Bool), σ 0 = pureProfile s move 0 →
      ((context s).game θ (environment s) (environment_mem s)).payoff σ 1 ≤
        s.market.chance * max (side s.terms s.market (move 0) true true)
            (side s.terms s.market (move 0) true false) +
          (1 - s.market.chance) * max (side s.terms s.market (move 0) false true)
            (side s.terms s.market (move 0) false false)⟩,
  ⟨"incentive/honest-play-is-nash-exactly-when-each-decision-is-right",
    ∀ (s : Setting) (θ : (arena s).Types), 0 < s.market.chance → s.market.chance < 1 →
      (((context s).game θ (environment s) (environment_mem s)).Nash (honest s) ↔
        (s.terms.rate - s.terms.collateral ≤
            (1 + s.terms.initiatorPremium) *
              (s.market.start * s.market.down * s.market.down)) ∧
          s.market.start * s.market.up * drift s.market ≤
            (1 + s.terms.participantPremium) * s.terms.rate)⟩,
  ⟨"plan/right-decisions-make-a-nash-profile",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan),
      InitiatorRight s.terms s.market p → ParticipantRight s.terms s.market p →
      ((context s).game θ (environment s) (environment_mem s)).Nash (planned s p)⟩,
  ⟨"plan/exact-payoffs",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan),
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 =
          expect s.market (planInitiator s.terms s.market p) ∧
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 =
          s.market.chance * participantValue s.terms s.market p true +
            (1 - s.market.chance) * participantValue s.terms s.market p false⟩,
  ⟨"plan/swap-completes-exactly-where-the-plan-locks-and-shows-the-secret",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan) (x : Moves) (h : (arena s).Hist),
      h ∈ (continued s θ (planned s p) x).support →
      outcomeOf (History.current h) =
        ⟨p.lock x.1, p.lock x.1 && p.reveal x, p.lock x.1 && p.reveal x⟩⟩,
  ⟨"entry/participant-with-a-right-plan-does-no-worse-than-keeping-its-token",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan), ParticipantRight s.terms s.market p →
      s.market.start * drift s.market * drift s.market ≤
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1⟩,
  ⟨"entry/initiator-with-a-right-plan-and-no-collateral-does-no-worse",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan), s.terms.collateral = 0 →
      InitiatorRight s.terms s.market p →
      s.terms.rate ≤
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0⟩,
  ⟨"instance/volatile-swap-honest-play-fails-and-a-plan-with-walking-away-is-nash",
    ∀ θ : (arena volatile).Types,
      ¬ ((context volatile).game θ (environment volatile) (environment_mem volatile)).Nash
          (honest volatile) ∧
        ((context volatile).game θ (environment volatile) (environment_mem volatile)).Nash
          (planned volatile cautious) ∧
        completionChance volatile.market cautious = 3 / 4⟩,
  ⟨"waiting/without-frictions-the-payoffs-are-the-base-payoffs",
    ∀ (t : Terms) (P : ℝ) (o : Outcome),
      initiatorNet t frictionless P o = initiatorPayoff t P o ∧
        participantNet t frictionless P o = participantPayoff t P o⟩,
  ⟨"waiting/initiator-completes-above-the-refunded-rate-less-collateral",
    ∀ (t : Terms) (f : Frictions) (P : ℝ),
      initiatorNet t f P abandoned ≤ initiatorNet t f P completed ↔
        f.refund * t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P⟩,
  ⟨"waiting/abandoned-participant-loses-when-collateral-is-below-the-wait",
    ∀ (t : Terms) (f : Frictions) (P : ℝ),
      participantNet t f P abandoned < P ↔ t.collateral < (1 - f.refund) * P⟩,
  ⟨"waiting/option-is-free-without-waiting-and-costs-with-it",
    ∀ (t : Terms) (f : Frictions) (P : ℝ),
      (f.refund = 1 → t.collateral = 0 →
          t.rate ≤ max (initiatorNet t f P completed) (initiatorNet t f P abandoned)) ∧
        (f.refund < 1 → 0 < t.rate → (1 + t.initiatorPremium) * P < t.rate →
          max (initiatorNet t f P completed) (initiatorNet t f P abandoned) < t.rate)⟩,
  ⟨"waiting/collateral-covers-every-path-exactly-when-it-covers-the-lowest-price",
    ∀ (k : Market) (t : Terms) (f : Frictions),
      (∀ x, f.refund * t.rate - t.collateral ≤ (1 + t.initiatorPremium) * price k x) ↔
        f.refund * t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤
          t.collateral⟩,
  ⟨"pledge/keeps-the-participant-locking-exactly-when-it-covers-a-rise",
    ∀ (k : Market) (t : Terms) (f : Frictions),
      (∀ rise : Bool, k.start * factor k rise * drift k - f.pledge ≤
          (1 + t.participantPremium) * t.rate) ↔
        k.start * k.up * drift k - (1 + t.participantPremium) * t.rate ≤ f.pledge⟩,
  ⟨"contract/invariant-holds-after-every-client-program",
    ∀ (Secret Hash : Type) [DecidableEq Hash] (L : Locks Secret Hash) (X : Type)
      (client : Protocol.Program (api Secret) X),
      ∀ out ∈ (client.run (service L)).support, Safe L out.1⟩,
  ⟨"contract/atomicity-for-every-client-program",
    ∀ (Secret Hash : Type) [DecidableEq Hash] (L : Locks Secret Hash) (X : Type)
      (client : Protocol.Program (api Secret) X), L.target Chain.a = L.target Chain.b →
      ∀ out ∈ (client.run (service L)).support,
        out.1.status Chain.b = Status.claimed →
        ∃ x, out.1.opened Chain.b = some x ∧
          (out.1.status Chain.a = Status.held → out.1.clock < L.deadline Chain.a →
            (tryClaim L out.1 Chain.a x).1.status Chain.a = Status.claimed)⟩,
  ⟨"contract/settled-locks-stay-settled",
    ∀ (Secret Hash : Type) [DecidableEq Hash] (L : Locks Secret Hash) (r : Ask Secret)
      (s : Escrow Secret) (c : Chain),
      s.status c = Status.claimed ∨ s.status c = Status.refunded →
      (handle L r s).1.status c = s.status c⟩,
  ⟨"contract/claims-and-refunds-succeed-only-under-their-conditions",
    ∀ (Secret Hash : Type) [DecidableEq Hash] (L : Locks Secret Hash) (s : Escrow Secret)
      (c : Chain) (x : Secret),
      ((tryClaim L s c x).2 = true →
          s.status c = Status.held ∧ s.clock < L.deadline c ∧ L.hash x = L.target c) ∧
        ((tryRefund L s c).2 = true → s.status c = Status.held ∧ L.deadline c ≤ s.clock)⟩,
  ⟨"contract/request-lists-recover-the-outcomes",
    phases (outcomeOfEscrow (afterRequests sampleLocks completeRequests)) = phases completed ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks abandonRequests)) = phases abandoned ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks declineRequests)) = phases declined ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks lateRequests)) = phases abandoned ∧
      phases (outcomeOfEscrow (afterRequests sampleLocks wrongRequests)) = phases abandoned⟩]

abbrev bundle : Verification.Bundle 2 := ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun s θ σ conforming h reached =>
      initiator_safe_against_any s θ σ conforming h reached
  · exact fun s θ σ conforming h reached =>
      participant_safe_against_any s θ σ conforming h reached
  · exact fun o => secret_needed o
  · exact fun s θ σ move follows i => pure_payoff s θ σ move follows i
  · exact honest_play
  · exact fun s θ => ⟨honest_initiator_payoff s θ, honest_participant_payoff s θ⟩
  · exact fun t P => ⟨initiator_reveals_iff t P, participant_content_iff t P⟩
  · exact fun s θ lower upper => honest_nash s θ lower upper
  · exact fun s θ canFall below => initiator_option_breaks s θ canFall below
  · exact fun s θ canRise above => participant_option_breaks s θ canRise above
  · exact fun t P => option_value t P
  · exact fun k t => collateral_covers_iff k t
  · exact fun k t => rate_covers_iff k t
  · exact fun k t => participant_outside k t
  · exact fun θ => honest_nash typical θ typical_lower typical_upper
  · exact fun s θ σ move follows => participant_expected_bound s θ σ move follows
  · exact fun s θ canRise canFall => honest_nash_iff s θ canRise canFall
  · exact fun s θ p initiatorRight participantRight =>
      plan_nash s θ p initiatorRight participantRight
  · exact fun s θ p => ⟨plan_initiator_payoff s θ p, plan_participant_payoff s θ p⟩
  · exact fun s θ p x h reached => plan_outcome s θ p x h reached
  · exact fun s θ p right => participant_no_worse s θ p right
  · exact fun s θ p bare right => initiator_no_worse s θ p bare right
  · exact fun θ => ⟨volatile_honest_fails θ,
      plan_nash volatile θ cautious volatile_initiator_right volatile_participant_right,
      volatile_completion⟩
  · exact fun t P o => ⟨initiatorNet_frictionless t P o, participantNet_frictionless t P o⟩
  · exact fun t f P => initiator_reveals_iff_waiting t f P
  · exact fun t f P => abandoned_loses_iff t f P
  · exact fun t f P => ⟨option_free t f P, option_costs t f P⟩
  · exact fun k t f => collateral_covers_waiting_iff k t f
  · exact fun k t f => pledge_covers_iff k t f
  · exact fun Secret Hash inst L X client => @every_client_safe Secret Hash inst L X client
  · exact fun Secret Hash inst L X client shared =>
      @every_client_atomic Secret Hash inst L X client shared
  · exact fun Secret Hash inst L r s c settled =>
      @settled_stays Secret Hash inst L r s c settled
  · exact fun Secret Hash inst L s c x =>
      ⟨@claim_needs Secret Hash inst L s c x, @refund_needs Secret Hash L s c⟩
  · exact request_outcomes

end Dovetail.Examples.TimelockSwap
