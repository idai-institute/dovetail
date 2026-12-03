import Dovetail.Finance.Swap.Plans
import Dovetail.Finance.Swap.Frictions

/-! A hashed timelock swap that always completes, against one in which a player walks away.

On a price path where a swap does not complete, the parties end with what they
started with, give or take the collateral, and the premium each puts on the
token it wants is lost. A swap that completes on every path keeps the premiums
there too, and a change of rate can share them.

The initiator is measured by its gain over keeping its tokens, which is its
payoff less the rate, so that swaps at different rates can be compared. The
participant is measured by its payoff.

* Room. For any terms, any market and any plan, what the plan gives the
  participant is at most its premium on the rate at which completing on every
  path would leave the initiator exactly as well off as the plan does. That
  rate is not negative. So the rates at which completing on every path is no
  worse for either party form a range that is never empty.
* The room is strict when some premium is positive and the plan fails to
  complete on a path of positive probability.
* At new terms with the same premiums and a rate in the range, completing on
  every path is no worse for either party than the plan; at a rate strictly
  inside it is better for both.
* A collateral of the rate less the initiator's premium on the lowest price,
  and a pledge of the expected price after a rise less the participant's
  premium rate, make each decision of completing right given what is then
  known.
* Without a pledge: if the participant's premium on the new rate covers the
  expected price after a rise, honest play at the new terms is a Nash profile
  of the arena's game, and is no worse for either party than the plan.

The plan's payoffs are those of the arena's game. The payoffs of completing at
the new terms are those of `Frictions` with no cost of waiting, and the pledge
is not in the arena: no equilibrium of an arena is claimed for the new terms
when a pledge is needed. Locked collateral and a posted pledge cost nothing
here. -/
noncomputable section
namespace Dovetail.Finance.Swap

/-- In every market, the final price is positive on every price path. -/
theorem price_pos (k : Market) (x : Moves) : 0 < price k x :=
  lt_of_lt_of_le (mul_pos (mul_pos k.start_pos k.down_pos) k.down_pos) (price_ge k x)

/-- A quantity that is no larger on every price path is no larger in expectation. -/
theorem expect_mono (k : Market) (f g : Moves → ℝ) (each : ∀ x, f x ≤ g x) :
    expect k f ≤ expect k g := by
  have rest : (0 : ℝ) ≤ 1 - k.chance := by linarith [k.chance_le_one]
  have both := mul_le_mul_of_nonneg_left (each (true, true))
    (mul_nonneg k.chance_nonneg k.chance_nonneg)
  have riseFall := mul_le_mul_of_nonneg_left (each (true, false))
    (mul_nonneg k.chance_nonneg rest)
  have fallRise := mul_le_mul_of_nonneg_left (each (false, true))
    (mul_nonneg rest k.chance_nonneg)
  have neither := mul_le_mul_of_nonneg_left (each (false, false)) (mul_nonneg rest rest)
  rw [expect_eq k f, expect_eq k g]
  linarith [both, riseFall, fallRise, neither]

/-- If it is also smaller on a path of positive probability, it is smaller in
expectation. -/
theorem expect_lt (k : Market) (f g : Moves → ℝ) (each : ∀ y, f y ≤ g y) (x : Moves)
    (likely : 0 < weight k x) (strict : f x < g x) : expect k f < expect k g := by
  have rest : (0 : ℝ) ≤ 1 - k.chance := by linarith [k.chance_le_one]
  have both := mul_le_mul_of_nonneg_left (each (true, true))
    (mul_nonneg k.chance_nonneg k.chance_nonneg)
  have riseFall := mul_le_mul_of_nonneg_left (each (true, false))
    (mul_nonneg k.chance_nonneg rest)
  have fallRise := mul_le_mul_of_nonneg_left (each (false, true))
    (mul_nonneg rest k.chance_nonneg)
  have neither := mul_le_mul_of_nonneg_left (each (false, false)) (mul_nonneg rest rest)
  rw [expect_eq k f, expect_eq k g]
  obtain ⟨first, second⟩ := x
  cases first with
  | false =>
    cases second with
    | false =>
      have gain : (1 - k.chance) * (1 - k.chance) * f (false, false) <
          (1 - k.chance) * (1 - k.chance) * g (false, false) :=
        mul_lt_mul_of_pos_left strict likely
      linarith [both, riseFall, fallRise, gain]
    | true =>
      have gain : (1 - k.chance) * k.chance * f (false, true) <
          (1 - k.chance) * k.chance * g (false, true) :=
        mul_lt_mul_of_pos_left strict likely
      linarith [both, riseFall, neither, gain]
  | true =>
    cases second with
    | false =>
      have gain : k.chance * (1 - k.chance) * f (true, false) <
          k.chance * (1 - k.chance) * g (true, false) :=
        mul_lt_mul_of_pos_left strict likely
      linarith [both, fallRise, neither, gain]
    | true =>
      have gain : k.chance * k.chance * f (true, true) <
          k.chance * k.chance * g (true, true) :=
        mul_lt_mul_of_pos_left strict likely
      linarith [riseFall, fallRise, neither, gain]

/-! ### Room on each price path -/

/-- On every price path, what the plan gives the participant is at most its
premium on what the initiator would have to give for completing there to leave
it as well off as the plan does. -/
theorem plan_path_room (t : Terms) (k : Market) (p : Plan) (x : Moves) :
    planParticipant t k p x ≤ (1 + t.participantPremium) *
      ((1 + t.initiatorPremium) * price k x + t.rate - planInitiator t k p x) := by
  have initiator := t.initiatorPremium_nonneg
  have participant := t.participantPremium_nonneg
  have value := (price_pos k x).le
  show (bif p.lock x.1 then lockAt t k p x else price k x) ≤ (1 + t.participantPremium) *
    ((1 + t.initiatorPremium) * price k x + t.rate -
      (bif p.lock x.1 then
        (bif p.reveal x then (1 + t.initiatorPremium) * price k x else t.rate - t.collateral)
      else t.rate))
  cases p.lock x.1 with
  | false =>
    show price k x ≤ (1 + t.participantPremium) *
      ((1 + t.initiatorPremium) * price k x + t.rate - t.rate)
    nlinarith [mul_nonneg initiator value, mul_nonneg participant value,
      mul_nonneg (mul_nonneg participant initiator) value]
  | true =>
    show (bif p.reveal x then (1 + t.participantPremium) * t.rate
        else price k x + t.collateral) ≤ (1 + t.participantPremium) *
      ((1 + t.initiatorPremium) * price k x + t.rate -
        (bif p.reveal x then (1 + t.initiatorPremium) * price k x else t.rate - t.collateral))
    cases p.reveal x with
    | false =>
      show price k x + t.collateral ≤ (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * price k x + t.rate - (t.rate - t.collateral))
      nlinarith [mul_nonneg initiator value, mul_nonneg participant value,
        mul_nonneg (mul_nonneg participant initiator) value,
        mul_nonneg participant t.collateral_nonneg]
    | true =>
      show (1 + t.participantPremium) * t.rate ≤ (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * price k x + t.rate - (1 + t.initiatorPremium) * price k x)
      exact le_of_eq (by ring)

/-- The inequality is strict on a path where the plan does not complete, if
some premium is positive. -/
theorem plan_path_room_strict (t : Terms) (k : Market) (p : Plan) (x : Moves)
    (wide : 0 < t.initiatorPremium + t.participantPremium)
    (stalls : (p.lock x.1 && p.reveal x) = false) :
    planParticipant t k p x < (1 + t.participantPremium) *
      ((1 + t.initiatorPremium) * price k x + t.rate - planInitiator t k p x) := by
  have initiator := t.initiatorPremium_nonneg
  have participant := t.participantPremium_nonneg
  have value := price_pos k x
  show (bif p.lock x.1 then lockAt t k p x else price k x) < (1 + t.participantPremium) *
    ((1 + t.initiatorPremium) * price k x + t.rate -
      (bif p.lock x.1 then
        (bif p.reveal x then (1 + t.initiatorPremium) * price k x else t.rate - t.collateral)
      else t.rate))
  cases decision : p.lock x.1 with
  | false =>
    show price k x < (1 + t.participantPremium) *
      ((1 + t.initiatorPremium) * price k x + t.rate - t.rate)
    nlinarith [mul_pos wide value, mul_nonneg (mul_nonneg participant initiator) value.le]
  | true =>
    show (bif p.reveal x then (1 + t.participantPremium) * t.rate
        else price k x + t.collateral) < (1 + t.participantPremium) *
      ((1 + t.initiatorPremium) * price k x + t.rate -
        (bif p.reveal x then (1 + t.initiatorPremium) * price k x else t.rate - t.collateral))
    cases shows : p.reveal x with
    | false =>
      show price k x + t.collateral < (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * price k x + t.rate - (t.rate - t.collateral))
      nlinarith [mul_pos wide value, mul_nonneg (mul_nonneg participant initiator) value.le,
        mul_nonneg participant t.collateral_nonneg]
    | true =>
      rw [decision, shows] at stalls
      exact absurd stalls (by decide)

/-- On every price path the plan gives the initiator at most its premium on
the price and its tokens. -/
theorem plan_initiator_le (t : Terms) (k : Market) (p : Plan) (x : Moves) :
    planInitiator t k p x ≤ (1 + t.initiatorPremium) * price k x + t.rate := by
  have base : 0 ≤ (1 + t.initiatorPremium) * price k x :=
    mul_nonneg (by linarith [t.initiatorPremium_nonneg]) (price_pos k x).le
  show (bif p.lock x.1 then
      (bif p.reveal x then (1 + t.initiatorPremium) * price k x else t.rate - t.collateral)
    else t.rate) ≤ (1 + t.initiatorPremium) * price k x + t.rate
  cases p.lock x.1 with
  | false =>
    show t.rate ≤ (1 + t.initiatorPremium) * price k x + t.rate
    linarith [base]
  | true =>
    show (bif p.reveal x then (1 + t.initiatorPremium) * price k x
      else t.rate - t.collateral) ≤ (1 + t.initiatorPremium) * price k x + t.rate
    cases p.reveal x with
    | false =>
      show t.rate - t.collateral ≤ (1 + t.initiatorPremium) * price k x + t.rate
      linarith [base, t.collateral_nonneg]
    | true =>
      show (1 + t.initiatorPremium) * price k x ≤ (1 + t.initiatorPremium) * price k x + t.rate
      linarith [t.rate_nonneg]

/-! ### Room in expectation -/

theorem room_expected (t : Terms) (k : Market) (p : Plan) :
    expect k (fun x => (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * price k x + t.rate - planInitiator t k p x)) =
      (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * (k.start * drift k * drift k) + t.rate -
          expect k (planInitiator t k p)) := by
  rw [← expected_price k]
  simp only [expect_eq]
  ring

/-- For any terms and market, the expectation over the price moves of the initiator's premium
price plus the rate, in closed form: the premium on the starting price times the expected factor
twice, plus the rate. -/
theorem ceiling_expected (t : Terms) (k : Market) :
    expect k (fun x => (1 + t.initiatorPremium) * price k x + t.rate) =
      (1 + t.initiatorPremium) * (k.start * drift k * drift k) + t.rate := by
  rw [← expected_price k]
  simp only [expect_eq]
  ring

/-- What the plan gives the participant is at most its premium on the rate at
which completing on every path leaves the initiator as well off as the plan. -/
theorem completion_room (t : Terms) (k : Market) (p : Plan) :
    expect k (planParticipant t k p) ≤
      (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * (k.start * drift k * drift k) + t.rate -
          expect k (planInitiator t k p)) :=
  le_of_le_of_eq
    (expect_mono k (planParticipant t k p)
      (fun x => (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * price k x + t.rate - planInitiator t k p x))
      (plan_path_room t k p))
    (room_expected t k p)

/-- Strictly less, when some premium is positive and the plan does not complete
on a path of positive probability. -/
theorem completion_room_strict (t : Terms) (k : Market) (p : Plan)
    (wide : 0 < t.initiatorPremium + t.participantPremium) (x : Moves)
    (likely : 0 < weight k x) (stalls : (p.lock x.1 && p.reveal x) = false) :
    expect k (planParticipant t k p) <
      (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * (k.start * drift k * drift k) + t.rate -
          expect k (planInitiator t k p)) :=
  lt_of_lt_of_eq
    (expect_lt k (planParticipant t k p)
      (fun y => (1 + t.participantPremium) *
        ((1 + t.initiatorPremium) * price k y + t.rate - planInitiator t k p y))
      (plan_path_room t k p) x likely (plan_path_room_strict t k p x wide stalls))
    (room_expected t k p)

/-- The rate at which completing on every path leaves the initiator as well
off as the plan is not negative. -/
theorem matching_rate_nonneg (t : Terms) (k : Market) (p : Plan) :
    0 ≤ (1 + t.initiatorPremium) * (k.start * drift k * drift k) + t.rate -
      expect k (planInitiator t k p) := by
  have below := le_of_le_of_eq
    (expect_mono k (planInitiator t k p)
      (fun x => (1 + t.initiatorPremium) * price k x + t.rate) (plan_initiator_le t k p))
    (ceiling_expected t k)
  linarith [below]

/-! ### Completing on every path at new terms -/

/-- The initiator's expected payoff when the swap completes on every path. -/
theorem initiatorNet_expected (k : Market) (t : Terms) (f : Frictions) :
    expect k (fun x => initiatorNet t f (price k x) completed) =
      (1 + t.initiatorPremium) * (k.start * drift k * drift k) := by
  simp only [expect_eq, initiatorNet_completed, price, factor, drift, Bool.cond_true,
    Bool.cond_false]
  ring

/-- The participant's expected payoff when the swap completes on every path. -/
theorem participantNet_expected (k : Market) (t : Terms) (f : Frictions) :
    expect k (fun x => participantNet t f (price k x) completed) =
      (1 + t.participantPremium) * t.rate := by
  simp only [expect_eq, participantNet_completed]
  ring

/-- The participant's payoff under a plan, as an expectation over the price paths. -/
theorem plan_participant_expect (s : Setting) (θ : (arena s).Types) (p : Plan) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 =
      expect s.market (planParticipant s.terms s.market p) :=
  (pure_payoff s θ (planned s p) (planMove p) (fun _ => rfl) 1).trans
    (congrArg (expect s.market) (funext (plan_worth_participant s p)))

/-- The room, for the payoffs of the arena's game under a plan. -/
theorem plan_room (s : Setting) (θ : (arena s).Types) (p : Plan) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
        (1 + s.terms.participantPremium) *
          ((1 + s.terms.initiatorPremium) *
              (s.market.start * drift s.market * drift s.market) + s.terms.rate -
            ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0) ∧
      0 ≤ (1 + s.terms.initiatorPremium) *
            (s.market.start * drift s.market * drift s.market) + s.terms.rate -
          ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 := by
  rw [plan_initiator_payoff s θ p, plan_participant_expect s θ p]
  exact ⟨completion_room s.terms s.market p, matching_rate_nonneg s.terms s.market p⟩

/-- The room is strict. For any setting and plan, if some premium is positive and the plan fails
to complete on a price path of positive probability, the participant's payoff under the plan is
strictly below its premium on the rate at which completing on every path would leave the
initiator exactly as well off as the plan does. The payoffs are those of the arena's game. -/
theorem plan_room_strict (s : Setting) (θ : (arena s).Types) (p : Plan)
    (wide : 0 < s.terms.initiatorPremium + s.terms.participantPremium) (x : Moves)
    (likely : 0 < weight s.market x) (stalls : (p.lock x.1 && p.reveal x) = false) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 <
      (1 + s.terms.participantPremium) *
        ((1 + s.terms.initiatorPremium) *
            (s.market.start * drift s.market * drift s.market) + s.terms.rate -
          ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0) := by
  rw [plan_initiator_payoff s θ p, plan_participant_expect s θ p]
  exact completion_room_strict s.terms s.market p wide x likely stalls

/-- At terms with the same premiums and a rate in the range, completing on
every path is no worse for either party than the plan: the initiator's gain
over keeping its tokens is at least as large, and so is the participant's
payoff. -/
theorem completion_no_worse (s : Setting) (θ : (arena s).Types) (p : Plan) (t : Terms)
    (f : Frictions) (sameInitiator : t.initiatorPremium = s.terms.initiatorPremium)
    (sameParticipant : t.participantPremium = s.terms.participantPremium)
    (low : ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
      (1 + s.terms.participantPremium) * t.rate)
    (high : t.rate ≤ (1 + s.terms.initiatorPremium) *
        (s.market.start * drift s.market * drift s.market) + s.terms.rate -
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 -
          s.terms.rate ≤
        expect s.market (fun x => initiatorNet t f (price s.market x) completed) - t.rate ∧
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
        expect s.market (fun x => participantNet t f (price s.market x) completed) := by
  rw [initiatorNet_expected, participantNet_expected, sameInitiator, sameParticipant]
  exact ⟨by linarith [high], low⟩

/-- At a rate strictly inside the range it is better for both. -/
theorem completion_better (s : Setting) (θ : (arena s).Types) (p : Plan) (t : Terms)
    (f : Frictions) (sameInitiator : t.initiatorPremium = s.terms.initiatorPremium)
    (sameParticipant : t.participantPremium = s.terms.participantPremium)
    (low : ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 <
      (1 + s.terms.participantPremium) * t.rate)
    (high : t.rate < (1 + s.terms.initiatorPremium) *
        (s.market.start * drift s.market * drift s.market) + s.terms.rate -
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 -
          s.terms.rate <
        expect s.market (fun x => initiatorNet t f (price s.market x) completed) - t.rate ∧
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 <
        expect s.market (fun x => participantNet t f (price s.market x) completed) := by
  rw [initiatorNet_expected, participantNet_expected, sameInitiator, sameParticipant]
  exact ⟨by linarith [high], low⟩

/-! ### What makes completing each party's choice -/

/-- No cost of waiting, and a pledge from the participant. -/
def pledged (amount : ℝ) (nonneg : 0 ≤ amount) : Frictions :=
  ⟨1, amount, zero_lt_one, le_refl 1, nonneg⟩

/-- Each decision of completing is right given what is then known: on every
price path the initiator does no better by walking away, and after either
first price move the participant does no better, in expectation over the
second, by not locking. -/
def CompletingRight (k : Market) (t : Terms) (f : Frictions) : Prop :=
  (∀ x, initiatorNet t f (price k x) abandoned ≤ initiatorNet t f (price k x) completed) ∧
    ∀ rise : Bool,
      k.chance * participantNet t f (price k (rise, true)) declined +
          (1 - k.chance) * participantNet t f (price k (rise, false)) declined ≤
        k.chance * participantNet t f (price k (rise, true)) completed +
          (1 - k.chance) * participantNet t f (price k (rise, false)) completed

/-- A collateral of the rate less the initiator's premium on the lowest price,
and a pledge of the expected price after a rise less the participant's premium
rate, make each decision of completing right. -/
theorem completion_enforced (k : Market) (t : Terms) (amount : ℝ) (nonneg : 0 ≤ amount)
    (collateral : t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤
      t.collateral)
    (pledge : k.start * k.up * drift k - (1 + t.participantPremium) * t.rate ≤ amount) :
    CompletingRight k t (pledged amount nonneg) := by
  have covered : (pledged amount nonneg).refund * t.rate -
      (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤ t.collateral := by
    show (1 : ℝ) * t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤
      t.collateral
    rw [one_mul]
    exact collateral
  exact both_cover k t (pledged amount nonneg) covered pledge

/-! ### Without a pledge -/

/-- The same market at other terms. -/
def Setting.withTerms (s : Setting) (t : Terms) : Setting := ⟨t, s.market⟩

/-- Without a pledge. At terms with the same premiums whose collateral covers
the lowest price, whose rate is in the range, and at which the participant's
premium rate covers the expected price after a rise, honest play is a Nash
profile of the arena's game at the new terms, and it is no worse for either
party than the plan at the old ones. -/
theorem completion_nash_no_worse (s : Setting) (θ : (arena s).Types) (p : Plan) (t : Terms)
    (θ' : (arena (s.withTerms t)).Types)
    (sameInitiator : t.initiatorPremium = s.terms.initiatorPremium)
    (sameParticipant : t.participantPremium = s.terms.participantPremium)
    (collateral : t.rate - (1 + t.initiatorPremium) *
      (s.market.start * s.market.down * s.market.down) ≤ t.collateral)
    (locks : s.market.start * s.market.up * drift s.market ≤
      (1 + t.participantPremium) * t.rate)
    (low : ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
      (1 + s.terms.participantPremium) * t.rate)
    (high : t.rate ≤ (1 + s.terms.initiatorPremium) *
        (s.market.start * drift s.market * drift s.market) + s.terms.rate -
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0) :
    ((context (s.withTerms t)).game θ' (environment (s.withTerms t))
        (environment_mem (s.withTerms t))).Nash (honest (s.withTerms t)) ∧
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 -
          s.terms.rate ≤
        ((context (s.withTerms t)).game θ' (environment (s.withTerms t))
          (environment_mem (s.withTerms t))).payoff (honest (s.withTerms t)) 0 - t.rate ∧
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
        ((context (s.withTerms t)).game θ' (environment (s.withTerms t))
          (environment_mem (s.withTerms t))).payoff (honest (s.withTerms t)) 1 := by
  refine ⟨honest_nash_expected (s.withTerms t) θ'
    ((collateral_covers_iff s.market t).mpr collateral) locks, ?_, ?_⟩
  · rw [honest_initiator_payoff (s.withTerms t) θ']
    show ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 -
        s.terms.rate ≤
      (1 + t.initiatorPremium) * (s.market.start * drift s.market * drift s.market) - t.rate
    rw [sameInitiator]
    linarith [high]
  · rw [honest_participant_payoff (s.withTerms t) θ']
    show ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
      (1 + t.participantPremium) * t.rate
    rw [sameParticipant]
    exact low

end Dovetail.Finance.Swap
