import Dovetail.Finance.Swap.Equilibrium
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

The initiator has already locked; whether to start is a comparison of the
expected payoffs certified here with keeping one's tokens. Two price moves, no
discounting, no fees, ideal hashes and deadlines. Between the participant's two
conditions, the price never above its premium rate and the expected price after
a rise not above it, nothing is certified. -/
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
        (honest typical)⟩]

abbrev bundle : Verification.Bundle 2 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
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

end Dovetail.Examples.TimelockSwap
