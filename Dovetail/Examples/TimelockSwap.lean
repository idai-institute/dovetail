import Dovetail.Finance.Swap.Plans
import Dovetail.Finance.Swap.Frictions
import Dovetail.Finance.Swap.Contract
import Dovetail.Finance.Swap.Completion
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

Completing against walking away: whatever plan the players follow, there is a
range of rates at which completing on every price path leaves the initiator at
least the same gain over keeping its tokens and the participant at least as
much, and the range has an interior when a premium is positive and the plan
fails to complete on a path of positive probability. A collateral and a pledge
make each decision of completing right. On the second instance a rate of
ninety-two with a collateral of twelve and a pledge of five is better for both
than the plan with walking away. The pledge is in the payoffs and not in the
arena, and without it honest play at that rate is not a Nash profile. A
collateral alone at the unchanged rate makes honest play a Nash profile and
costs the initiator five; without a pledge no terms at which honest play is a
Nash profile on that market leave the initiator as well off as the plan with
walking away. The improvement at ninety-two survives a cost of locked capital
of up to a quarter of the amount locked.

No pledge is needed when the participant's premium on the new rate covers the
expected price after a rise: honest play at the new terms is then a Nash
profile of the arena's game and is no worse for either party. With the
participant's premium at three tenths, a rate of ninety-four with a collateral
of fourteen is such terms, and both parties do strictly better than under the
plan with walking away.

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

/-- On the certified swap, on every price path the initiator's premium on the final price is at
least the rate less the collateral. -/
theorem typical_lower : ∀ x, typical.terms.rate - typical.terms.collateral ≤
    (1 + typical.terms.initiatorPremium) * price typical.market x := by
  refine (collateral_covers_iff typical.market typical.terms).mpr ?_
  show (100 : ℝ) - (1 + 1 / 4) * (100 * (9 / 10) * (9 / 10)) ≤ 0
  norm_num

/-- On the certified swap, on every price path the final price is at most the participant's
premium on the rate. -/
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

/-- On the second swap, the cautious plan's decision for the initiator is right on every price
path: show the secret unless the price fell twice. -/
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

/-- On the second swap, the cautious plan's decision for the participant is right after either
first price move: lock. -/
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

/-- On the second swap, honest play is not a Nash profile of the arena's game, whatever the
players' types. -/
theorem volatile_honest_fails (θ : (arena volatile).Types) :
    ¬ ((context volatile).game θ (environment volatile) (environment_mem volatile)).Nash
      (honest volatile) := by
  refine initiator_option_breaks volatile θ ?_ ?_
  · show (1 / 2 : ℝ) < 1
    norm_num
  · show (1 + 1 / 4 : ℝ) * (100 * (4 / 5) * (4 / 5)) < 100 - 0
    norm_num

/-- On the second swap, the cautious plan completes with probability three quarters. -/
theorem volatile_completion : completionChance volatile.market cautious = 3 / 4 := by
  show expect volatile.market
    (fun x => bif cautious.lock x.1 && cautious.reveal x then 1 else 0) = 3 / 4
  rw [expect_eq]
  show (1 / 2 : ℝ) * (1 / 2) * 1 + 1 / 2 * (1 - 1 / 2) * 1 + (1 - 1 / 2) * (1 / 2) * 1 +
    (1 - 1 / 2) * (1 - 1 / 2) * 0 = 3 / 4
  norm_num

/-- The second swap at a rate of ninety-two with a collateral of twelve. -/
def settledTerms : Terms :=
  ⟨92, 12, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

def settled : Setting := ⟨settledTerms, volatileMarket⟩

/-- No cost of waiting and a pledge of five from the participant. -/
def settledPledge : Frictions := pledged 5 (by norm_num)

/-- The initiator's payoff from the plan with walking away. -/
theorem cautious_initiator (θ : (arena volatile).Types) :
    ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
      (planned volatile cautious) 0 = 130 := by
  rw [plan_initiator_payoff, expect_eq]
  show (1 / 2 : ℝ) * (1 / 2) * ((1 + 1 / 4) * (100 * (6 / 5) * (6 / 5))) +
      1 / 2 * (1 - 1 / 2) * ((1 + 1 / 4) * (100 * (6 / 5) * (4 / 5))) +
      (1 - 1 / 2) * (1 / 2) * ((1 + 1 / 4) * (100 * (4 / 5) * (6 / 5))) +
      (1 - 1 / 2) * (1 - 1 / 2) * (100 - 0) = 130
  norm_num

/-- The participant's payoff from the plan with walking away. -/
theorem cautious_participant (θ : (arena volatile).Types) :
    ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
      (planned volatile cautious) 1 = 439 / 4 := by
  rw [plan_participant_expect, expect_eq]
  show (1 / 2 : ℝ) * (1 / 2) * ((1 + 1 / 4) * 100) +
      1 / 2 * (1 - 1 / 2) * ((1 + 1 / 4) * 100) +
      (1 - 1 / 2) * (1 / 2) * ((1 + 1 / 4) * 100) +
      (1 - 1 / 2) * (1 - 1 / 2) * (100 * (4 / 5) * (4 / 5) + 0) = 439 / 4
  norm_num

/-- Completing on every path at the new terms is better for both than the plan
with walking away at the old ones. -/
theorem settled_better (θ : (arena volatile).Types) :
    ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
          (planned volatile cautious) 0 - volatile.terms.rate <
        expect volatile.market
            (fun x => initiatorNet settledTerms settledPledge (price volatile.market x)
              completed) - settledTerms.rate ∧
      ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
          (planned volatile cautious) 1 <
        expect volatile.market
          (fun x => participantNet settledTerms settledPledge (price volatile.market x)
            completed) := by
  refine completion_better volatile θ cautious settledTerms settledPledge rfl rfl ?_ ?_
  · rw [cautious_participant]
    show (439 / 4 : ℝ) < (1 + 1 / 4) * 92
    norm_num
  · rw [cautious_initiator]
    show (92 : ℝ) < (1 + 1 / 4) * (100 * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) *
      (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))) + 100 - 130
    norm_num

/-- At the new terms each decision of completing is right. -/
theorem settled_right : CompletingRight volatile.market settledTerms settledPledge := by
  refine completion_enforced volatile.market settledTerms 5 (by norm_num) ?_ ?_
  · show (92 : ℝ) - (1 + 1 / 4) * (100 * (4 / 5) * (4 / 5)) ≤ 12
    norm_num
  · show (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) - (1 + 1 / 4) * 92 ≤ 5
    norm_num

/-- Without the pledge, honest play at the new terms is not a Nash profile of
the arena's game: the participant keeps its token after a rise. -/
theorem settled_needs_pledge (θ : (arena settled).Types) :
    ¬ ((context settled).game θ (environment settled) (environment_mem settled)).Nash
      (honest settled) := by
  refine participant_option_breaks settled θ ?_ ?_
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show (1 + 1 / 4 : ℝ) * 92 < 100 * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))
    norm_num

/-- The second swap at its rate of one hundred with a collateral of twenty and
no pledge: the remedy of a deposit from the initiator, at an unchanged rate. -/
def remedyTerms : Terms :=
  ⟨100, 20, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

def remedy : Setting := ⟨remedyTerms, volatileMarket⟩

/-- With the collateral alone, honest play is a Nash profile of the arena's
game and the swap completes on every path. The initiator's gain over keeping
its tokens is twenty-five, below the thirty of the plan with walking away, and
the participant's payoff is one hundred and twenty-five. -/
theorem remedy_completes (θ : (arena remedy).Types) :
    ((context remedy).game θ (environment remedy) (environment_mem remedy)).Nash
        (honest remedy) ∧
      ((context remedy).game θ (environment remedy) (environment_mem remedy)).payoff
          (honest remedy) 0 - remedy.terms.rate = 25 ∧
      ((context remedy).game θ (environment remedy) (environment_mem remedy)).payoff
          (honest remedy) 1 = 125 := by
  refine ⟨honest_nash_expected remedy θ ?_ ?_, ?_, ?_⟩
  · refine (collateral_covers_iff remedy.market remedy.terms).mpr ?_
    show (100 : ℝ) - (1 + 1 / 4) * (100 * (4 / 5) * (4 / 5)) ≤ 20
    norm_num
  · show (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) ≤ (1 + 1 / 4) * 100
    norm_num
  · rw [honest_initiator_payoff]
    show (1 + 1 / 4 : ℝ) * (100 * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) *
      (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))) - 100 = 25
    norm_num
  · rw [honest_participant_payoff]
    show (1 + 1 / 4 : ℝ) * 100 = 125
    norm_num

/-- The second market at any terms. -/
def volatileAt (t : Terms) : Setting := ⟨t, volatileMarket⟩

/-- Without a pledge, at any terms with the same premiums at which honest play
is a Nash profile on the second market, the initiator's gain over keeping its
tokens is at most twenty-nine, below the thirty of the plan with walking away. -/
theorem bare_completion_costs (t : Terms) (θ : (arena (volatileAt t)).Types)
    (sameInitiator : t.initiatorPremium = 1 / 4)
    (sameParticipant : t.participantPremium = 1 / 4)
    (nash : ((context (volatileAt t)).game θ (environment (volatileAt t))
      (environment_mem (volatileAt t))).Nash (honest (volatileAt t))) :
    ((context (volatileAt t)).game θ (environment (volatileAt t))
      (environment_mem (volatileAt t))).payoff (honest (volatileAt t)) 0 - t.rate ≤ 29 := by
  have canRise : (0 : ℝ) < 1 / 2 := by norm_num
  have canFall : (1 / 2 : ℝ) < 1 := by norm_num
  have conditions := (honest_nash_iff (volatileAt t) θ canRise canFall).mp nash
  have upper : (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) ≤
      (1 + t.participantPremium) * t.rate := conditions.2
  have rise : (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) = 120 := by
    norm_num
  have full : (1 + 1 / 4 : ℝ) * (100 * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) *
      (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))) = 125 := by
    norm_num
  rw [rise, sameParticipant] at upper
  rw [honest_initiator_payoff]
  show (1 + t.initiatorPremium) * (100 * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) *
    (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))) - t.rate ≤ 29
  rw [sameInitiator, full]
  linarith [upper]

/-- The improvement at ninety-two survives a cost of locked capital of up to a
quarter of the amount locked, charged to the initiator on its collateral and to
the participant on its pledge. -/
theorem settled_with_capital_cost (θ : (arena volatile).Types) (cost : ℝ)
    (within : cost ≤ 1 / 4) :
    ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
          (planned volatile cautious) 0 - volatile.terms.rate ≤
        expect volatile.market
            (fun x => initiatorNet settledTerms settledPledge (price volatile.market x)
              completed) - settledTerms.rate - cost * settledTerms.collateral ∧
      ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
          (planned volatile cautious) 1 <
        expect volatile.market
            (fun x => participantNet settledTerms settledPledge (price volatile.market x)
              completed) - cost * settledPledge.pledge := by
  have full : (1 + 1 / 4 : ℝ) * (100 * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) *
      (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))) = 125 := by
    norm_num
  have premium : (1 + 1 / 4 : ℝ) * 92 = 115 := by norm_num
  rw [cautious_initiator, cautious_participant, initiatorNet_expected, participantNet_expected]
  show (130 : ℝ) - 100 ≤ (1 + 1 / 4) * (100 * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) *
      (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))) - 92 - cost * 12 ∧
    (439 / 4 : ℝ) < (1 + 1 / 4) * 92 - cost * 5
  rw [full, premium]
  constructor
  · linarith [within]
  · linarith [within]

/-- The second instance with a participant that values the initiator's tokens
three tenths above the market. -/
def keenTerms : Terms :=
  ⟨100, 0, 1 / 4, 3 / 10, by norm_num, le_refl 0, by norm_num, by norm_num⟩

def keen : Setting := ⟨keenTerms, volatileMarket⟩

/-- A rate of ninety-four with a collateral of fourteen and no pledge. -/
def keenSecuredTerms : Terms :=
  ⟨94, 14, 1 / 4, 3 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩

def keenSecured : Setting := ⟨keenSecuredTerms, volatileMarket⟩

/-- On the swap with the participant's premium at three tenths and no collateral, the cautious
plan's decision for the initiator is right on every price path. -/
theorem keen_initiator_right : InitiatorRight keen.terms keen.market cautious := by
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

/-- On the swap with the participant's premium at three tenths and no collateral, the cautious
plan's decision for the participant is right after either first price move. -/
theorem keen_participant_right : ParticipantRight keen.terms keen.market cautious := by
  intro rise
  cases rise with
  | false =>
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show (100 : ℝ) * (4 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) ≤
      1 / 2 * ((1 + 3 / 10) * 100) + (1 - 1 / 2) * (100 * (4 / 5) * (4 / 5) + 0)
    norm_num
  | true =>
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) ≤
      1 / 2 * ((1 + 3 / 10) * 100) + (1 - 1 / 2) * ((1 + 3 / 10) * 100)
    norm_num

/-- On the swap with the participant's premium at three tenths and no collateral, honest play is
not a Nash profile of the arena's game, whatever the players' types. -/
theorem keen_honest_fails (θ : (arena keen).Types) :
    ¬ ((context keen).game θ (environment keen) (environment_mem keen)).Nash
      (honest keen) := by
  refine initiator_option_breaks keen θ ?_ ?_
  · show (1 / 2 : ℝ) < 1
    norm_num
  · show (1 + 1 / 4 : ℝ) * (100 * (4 / 5) * (4 / 5)) < 100 - 0
    norm_num

/-- The initiator's gain over keeping its tokens under the plan with walking away. -/
theorem keen_cautious_gain (θ : (arena keen).Types) :
    ((context keen).game θ (environment keen) (environment_mem keen)).payoff
      (planned keen cautious) 0 - keen.terms.rate = 30 := by
  rw [plan_initiator_payoff, expect_eq]
  show (1 / 2 : ℝ) * (1 / 2) * ((1 + 1 / 4) * (100 * (6 / 5) * (6 / 5))) +
      1 / 2 * (1 - 1 / 2) * ((1 + 1 / 4) * (100 * (6 / 5) * (4 / 5))) +
      (1 - 1 / 2) * (1 / 2) * ((1 + 1 / 4) * (100 * (4 / 5) * (6 / 5))) +
      (1 - 1 / 2) * (1 - 1 / 2) * (100 - 0) - 100 = 30
  norm_num

/-- The participant's payoff under the plan with walking away. -/
theorem keen_cautious_participant (θ : (arena keen).Types) :
    ((context keen).game θ (environment keen) (environment_mem keen)).payoff
      (planned keen cautious) 1 = 227 / 2 := by
  rw [plan_participant_expect, expect_eq]
  show (1 / 2 : ℝ) * (1 / 2) * ((1 + 3 / 10) * 100) +
      1 / 2 * (1 - 1 / 2) * ((1 + 3 / 10) * 100) +
      (1 - 1 / 2) * (1 / 2) * ((1 + 3 / 10) * 100) +
      (1 - 1 / 2) * (1 - 1 / 2) * (100 * (4 / 5) * (4 / 5) + 0) = 227 / 2
  norm_num

/-- At ninety-four with a collateral of fourteen and no pledge, honest play is
a Nash profile of the arena's game, the initiator's gain is thirty-one and the
participant ends with 122.2. -/
theorem keenSecured_completes (θ : (arena keenSecured).Types) :
    ((context keenSecured).game θ (environment keenSecured)
        (environment_mem keenSecured)).Nash (honest keenSecured) ∧
      ((context keenSecured).game θ (environment keenSecured)
          (environment_mem keenSecured)).payoff (honest keenSecured) 0 -
        keenSecured.terms.rate = 31 ∧
      ((context keenSecured).game θ (environment keenSecured)
          (environment_mem keenSecured)).payoff (honest keenSecured) 1 = 611 / 5 := by
  refine ⟨honest_nash_expected keenSecured θ ?_ ?_, ?_, ?_⟩
  · refine (collateral_covers_iff keenSecured.market keenSecured.terms).mpr ?_
    show (94 : ℝ) - (1 + 1 / 4) * (100 * (4 / 5) * (4 / 5)) ≤ 14
    norm_num
  · show (100 : ℝ) * (6 / 5) * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) ≤
      (1 + 3 / 10) * 94
    norm_num
  · rw [honest_initiator_payoff]
    show (1 + 1 / 4 : ℝ) * (100 * (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5)) *
      (1 / 2 * (6 / 5) + (1 - 1 / 2) * (4 / 5))) - 94 = 31
    norm_num
  · rw [honest_participant_payoff]
    show (1 + 3 / 10 : ℝ) * 94 = 611 / 5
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
      phases (outcomeOfEscrow (afterRequests sampleLocks wrongRequests)) = phases abandoned⟩,
  ⟨"completion/any-plan-leaves-a-range-of-rates-at-which-completing-is-no-worse",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan),
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
          (1 + s.terms.participantPremium) *
            ((1 + s.terms.initiatorPremium) *
                (s.market.start * drift s.market * drift s.market) + s.terms.rate -
              ((context s).game θ (environment s) (environment_mem s)).payoff
                (planned s p) 0) ∧
        0 ≤ (1 + s.terms.initiatorPremium) *
              (s.market.start * drift s.market * drift s.market) + s.terms.rate -
            ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0⟩,
  ⟨"completion/the-range-has-an-interior-when-the-plan-stalls-on-a-likely-path",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan) (x : Moves),
      0 < s.terms.initiatorPremium + s.terms.participantPremium → 0 < weight s.market x →
      (p.lock x.1 && p.reveal x) = false →
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 <
        (1 + s.terms.participantPremium) *
          ((1 + s.terms.initiatorPremium) *
              (s.market.start * drift s.market * drift s.market) + s.terms.rate -
            ((context s).game θ (environment s) (environment_mem s)).payoff
              (planned s p) 0)⟩,
  ⟨"completion/completing-at-a-rate-in-the-range-is-no-worse-for-either",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan) (t : Terms) (f : Frictions),
      t.initiatorPremium = s.terms.initiatorPremium →
      t.participantPremium = s.terms.participantPremium →
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
        (1 + s.terms.participantPremium) * t.rate →
      t.rate ≤ (1 + s.terms.initiatorPremium) *
          (s.market.start * drift s.market * drift s.market) + s.terms.rate -
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 →
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 -
            s.terms.rate ≤
          expect s.market (fun x => initiatorNet t f (price s.market x) completed) - t.rate ∧
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
          expect s.market (fun x => participantNet t f (price s.market x) completed)⟩,
  ⟨"completion/completing-at-a-rate-strictly-inside-is-better-for-both",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan) (t : Terms) (f : Frictions),
      t.initiatorPremium = s.terms.initiatorPremium →
      t.participantPremium = s.terms.participantPremium →
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 <
        (1 + s.terms.participantPremium) * t.rate →
      t.rate < (1 + s.terms.initiatorPremium) *
          (s.market.start * drift s.market * drift s.market) + s.terms.rate -
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 →
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 -
            s.terms.rate <
          expect s.market (fun x => initiatorNet t f (price s.market x) completed) - t.rate ∧
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 <
          expect s.market (fun x => participantNet t f (price s.market x) completed)⟩,
  ⟨"completion/collateral-and-pledge-make-each-decision-of-completing-right",
    ∀ (k : Market) (t : Terms) (amount : ℝ) (nonneg : 0 ≤ amount),
      t.rate - (1 + t.initiatorPremium) * (k.start * k.down * k.down) ≤ t.collateral →
      k.start * k.up * drift k - (1 + t.participantPremium) * t.rate ≤ amount →
      CompletingRight k t (pledged amount nonneg)⟩,
  ⟨"instance/volatile-swap-at-ninety-two-with-collateral-and-pledge-is-better-for-both",
    ∀ θ : (arena volatile).Types,
      ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
          (planned volatile cautious) 0 = 130 ∧
        ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
          (planned volatile cautious) 1 = 439 / 4 ∧
        (((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
              (planned volatile cautious) 0 - volatile.terms.rate <
            expect volatile.market
                (fun x => initiatorNet settledTerms settledPledge (price volatile.market x)
                  completed) - settledTerms.rate ∧
          ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
              (planned volatile cautious) 1 <
            expect volatile.market
              (fun x => participantNet settledTerms settledPledge (price volatile.market x)
                completed)) ∧
        CompletingRight volatile.market settledTerms settledPledge⟩,
  ⟨"boundary/without-the-pledge-honest-play-at-ninety-two-is-not-nash",
    ∀ θ : (arena settled).Types,
      ¬ ((context settled).game θ (environment settled) (environment_mem settled)).Nash
        (honest settled)⟩,
  ⟨"instance/collateral-alone-at-the-same-rate-completes-and-costs-the-initiator",
    ∀ θ : (arena remedy).Types,
      ((context remedy).game θ (environment remedy) (environment_mem remedy)).Nash
          (honest remedy) ∧
        ((context remedy).game θ (environment remedy) (environment_mem remedy)).payoff
            (honest remedy) 0 - remedy.terms.rate = 25 ∧
        ((context remedy).game θ (environment remedy) (environment_mem remedy)).payoff
            (honest remedy) 1 = 125⟩,
  ⟨"boundary/without-a-pledge-terms-that-always-complete-leave-the-initiator-below-thirty",
    ∀ (t : Terms) (θ : (arena (volatileAt t)).Types),
      t.initiatorPremium = 1 / 4 → t.participantPremium = 1 / 4 →
      ((context (volatileAt t)).game θ (environment (volatileAt t))
        (environment_mem (volatileAt t))).Nash (honest (volatileAt t)) →
      ((context (volatileAt t)).game θ (environment (volatileAt t))
        (environment_mem (volatileAt t))).payoff (honest (volatileAt t)) 0 - t.rate ≤ 29⟩,
  ⟨"instance/the-improvement-at-ninety-two-survives-a-capital-cost-of-a-quarter",
    ∀ (θ : (arena volatile).Types) (cost : ℝ), cost ≤ 1 / 4 →
      ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
            (planned volatile cautious) 0 - volatile.terms.rate ≤
          expect volatile.market
              (fun x => initiatorNet settledTerms settledPledge (price volatile.market x)
                completed) - settledTerms.rate - cost * settledTerms.collateral ∧
        ((context volatile).game θ (environment volatile) (environment_mem volatile)).payoff
            (planned volatile cautious) 1 <
          expect volatile.market
              (fun x => participantNet settledTerms settledPledge (price volatile.market x)
                completed) - cost * settledPledge.pledge⟩,
  ⟨"completion/without-a-pledge-honest-play-at-a-rate-in-the-range-is-nash-and-no-worse",
    ∀ (s : Setting) (θ : (arena s).Types) (p : Plan) (t : Terms)
      (θ' : (arena (s.withTerms t)).Types),
      t.initiatorPremium = s.terms.initiatorPremium →
      t.participantPremium = s.terms.participantPremium →
      t.rate - (1 + t.initiatorPremium) *
        (s.market.start * s.market.down * s.market.down) ≤ t.collateral →
      s.market.start * s.market.up * drift s.market ≤ (1 + t.participantPremium) * t.rate →
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
        (1 + s.terms.participantPremium) * t.rate →
      t.rate ≤ (1 + s.terms.initiatorPremium) *
          (s.market.start * drift s.market * drift s.market) + s.terms.rate -
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 →
      ((context (s.withTerms t)).game θ' (environment (s.withTerms t))
          (environment_mem (s.withTerms t))).Nash (honest (s.withTerms t)) ∧
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 -
            s.terms.rate ≤
          ((context (s.withTerms t)).game θ' (environment (s.withTerms t))
            (environment_mem (s.withTerms t))).payoff (honest (s.withTerms t)) 0 - t.rate ∧
        ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 ≤
          ((context (s.withTerms t)).game θ' (environment (s.withTerms t))
            (environment_mem (s.withTerms t))).payoff (honest (s.withTerms t)) 1⟩,
  ⟨"instance/collateral-alone-at-a-lower-rate-is-an-equilibrium-and-better-for-both",
    ∀ (θ : (arena keen).Types) (θ' : (arena keenSecured).Types),
      ¬ ((context keen).game θ (environment keen) (environment_mem keen)).Nash
          (honest keen) ∧
        ((context keen).game θ (environment keen) (environment_mem keen)).Nash
          (planned keen cautious) ∧
        ((context keen).game θ (environment keen) (environment_mem keen)).payoff
          (planned keen cautious) 0 - keen.terms.rate = 30 ∧
        ((context keen).game θ (environment keen) (environment_mem keen)).payoff
          (planned keen cautious) 1 = 227 / 2 ∧
        ((context keenSecured).game θ' (environment keenSecured)
          (environment_mem keenSecured)).Nash (honest keenSecured) ∧
        ((context keenSecured).game θ' (environment keenSecured)
            (environment_mem keenSecured)).payoff (honest keenSecured) 0 -
          keenSecured.terms.rate = 31 ∧
        ((context keenSecured).game θ' (environment keenSecured)
          (environment_mem keenSecured)).payoff (honest keenSecured) 1 = 611 / 5⟩]

abbrev bundle : Verification.Bundle 2 := ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

/-- Every named requirement of the timelock swap bundle holds for its model. -/
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact fun s θ p => plan_room s θ p
  · exact fun s θ p x wide likely stalls => plan_room_strict s θ p wide x likely stalls
  · exact fun s θ p t f sameInitiator sameParticipant low high =>
      completion_no_worse s θ p t f sameInitiator sameParticipant low high
  · exact fun s θ p t f sameInitiator sameParticipant low high =>
      completion_better s θ p t f sameInitiator sameParticipant low high
  · exact fun k t amount nonneg collateral pledge =>
      completion_enforced k t amount nonneg collateral pledge
  · exact fun θ => ⟨cautious_initiator θ, cautious_participant θ, settled_better θ,
      settled_right⟩
  · exact fun θ => settled_needs_pledge θ
  · exact fun θ => remedy_completes θ
  · exact fun t θ sameInitiator sameParticipant nash =>
      bare_completion_costs t θ sameInitiator sameParticipant nash
  · exact fun θ cost within => settled_with_capital_cost θ cost within
  · exact fun s θ p t θ' sameInitiator sameParticipant collateral locks low high =>
      completion_nash_no_worse s θ p t θ' sameInitiator sameParticipant collateral locks
        low high
  · exact fun θ θ' => ⟨keen_honest_fails θ,
      plan_nash keen θ cautious keen_initiator_right keen_participant_right,
      keen_cautious_gain θ, keen_cautious_participant θ, (keenSecured_completes θ').1,
      (keenSecured_completes θ').2.1, (keenSecured_completes θ').2.2⟩

end Dovetail.Examples.TimelockSwap
