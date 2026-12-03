import Dovetail.Finance.Swap.Expected

/-! A hashed timelock swap in which the players walk away when it pays.

Honest play completes the swap on every price path. A plan lets each player
use what it sees: the participant decides whether to lock after the first
price move, and the initiator decides whether to show the secret after both,
if the participant has locked. The participant uses the secret whenever it has
been shown.

* A plan in which each decision is right given what is then known is a Nash
  profile of the arena's game, against arbitrary strategies. The initiator's
  decision must be right on each price path: show the secret where its premium
  price is at least the rate less the collateral, and walk away where it is at
  most that. The participant's must be right in expectation over the second
  move: lock after a first move where locking is worth at least the expected
  price, and keep its token where it is worth at most that. What locking is
  worth takes the initiator's plan into account: the participant's premium
  rate on the paths where the secret is shown, and its token back with the
  collateral on the others.
* The payoffs of a plan are exact, and the swap completes on exactly the price
  paths on which the plan locks and shows the secret.
* A participant whose plan is right never does worse than keeping its token,
  in expectation. With no collateral, an initiator whose plan is right never
  does worse than keeping its tokens: its choice costs it nothing.

Nothing is said about plans that are wrong somewhere, or about which plan the
players will follow when more than one is right. -/
noncomputable section
namespace Dovetail.Finance.Swap
open scoped BigOperators
set_option maxRecDepth 8192

/-- What each player does with what it sees: whether the participant locks
after the first price move, and whether the initiator shows the secret after
both moves, the participant having locked. -/
structure Plan where
  lock : Bool → Bool
  reveal : Moves → Bool

/-- The rule a plan gives each player. The participant uses the secret
whenever it has been shown. -/
def planMove (p : Plan) (j : Fin 2) : Sight → Bool
  | (round, first, second, locked, revealed, _) =>
    if j = 0 then (if round = 1 then locked && p.reveal (first, second) else false)
    else (if round = 0 then p.lock first else if round = 2 then revealed else false)

def planned (s : Setting) (p : Plan) : (arena s).Profile := pureProfile s (planMove p)

/-- The final state of a plan on each price path. -/
theorem plan_play (p : Plan) (x : Moves) :
    play (planMove p) x =
      (x, 3, p.lock x.1, p.lock x.1 && p.reveal x, p.lock x.1 && p.reveal x) := by
  rcases x with ⟨first, second⟩
  rfl

/-- On any board at the end of the third round, the initiator's payoff is that of the outcome the
board records, at the final price. -/
theorem worth_initiator_board (s : Setting) (x : Moves) (locked revealed claimed : Bool) :
    worth s (x, 3, locked, revealed, claimed) 0 =
      initiatorPayoff s.terms (price s.market x) ⟨locked, revealed, claimed⟩ :=
  ite_eq_left rfl

/-- On any board at the end of the third round, the participant's payoff is that of the outcome
the board records, at the final price. -/
theorem worth_participant_board (s : Setting) (x : Moves) (locked revealed claimed : Bool) :
    worth s (x, 3, locked, revealed, claimed) 1 =
      participantPayoff s.terms (price s.market x) ⟨locked, revealed, claimed⟩ :=
  ite_eq_right (by decide)

/-- What the participant ends with on a price path after locking: its premium
rate if the plan shows the secret, and its token with the collateral if not. -/
def lockAt (t : Terms) (k : Market) (p : Plan) (x : Moves) : ℝ :=
  bif p.reveal x then (1 + t.participantPremium) * t.rate else price k x + t.collateral

/-- What locking is worth after a first price move, in expectation over the second. -/
def lockValue (t : Terms) (k : Market) (p : Plan) (rise : Bool) : ℝ :=
  k.chance * lockAt t k p (rise, true) + (1 - k.chance) * lockAt t k p (rise, false)

/-- What keeping the token is worth after a first price move: the expected final price. -/
def keepValue (k : Market) (rise : Bool) : ℝ := k.start * factor k rise * drift k

/-- What the plan gives the participant after a first price move, in expectation. -/
def participantValue (t : Terms) (k : Market) (p : Plan) (rise : Bool) : ℝ :=
  bif p.lock rise then lockValue t k p rise else keepValue k rise

/-- What the plan gives the participant on a price path. -/
def planParticipant (t : Terms) (k : Market) (p : Plan) (x : Moves) : ℝ :=
  bif p.lock x.1 then lockAt t k p x else price k x

/-- What the plan gives the initiator on a price path. -/
def planInitiator (t : Terms) (k : Market) (p : Plan) (x : Moves) : ℝ :=
  bif p.lock x.1 then
    (bif p.reveal x then (1 + t.initiatorPremium) * price k x else t.rate - t.collateral)
  else t.rate

/-- On every price path, when both players follow a plan the participant's payoff in the arena is
the payoff the plan states for it. -/
theorem plan_worth_participant (s : Setting) (p : Plan) (x : Moves) :
    worth s (play (planMove p) x) 1 = planParticipant s.terms s.market p x := by
  rw [plan_play p x, worth_participant_board]
  show participantPayoff s.terms (price s.market x)
      ⟨p.lock x.1, p.lock x.1 && p.reveal x, p.lock x.1 && p.reveal x⟩ =
    bif p.lock x.1 then lockAt s.terms s.market p x else price s.market x
  cases p.lock x.1 with
  | false => exact participant_declined _ _
  | true =>
    show participantPayoff s.terms (price s.market x) ⟨true, p.reveal x, p.reveal x⟩ =
      bif p.reveal x then (1 + s.terms.participantPremium) * s.terms.rate
        else price s.market x + s.terms.collateral
    cases p.reveal x with
    | false => exact participant_abandoned _ _
    | true => exact participant_completed _ _

/-- On every price path, when both players follow a plan the initiator's payoff in the arena is
the payoff the plan states for it. -/
theorem plan_worth_initiator (s : Setting) (p : Plan) (x : Moves) :
    worth s (play (planMove p) x) 0 = planInitiator s.terms s.market p x := by
  rw [plan_play p x, worth_initiator_board]
  show initiatorPayoff s.terms (price s.market x)
      ⟨p.lock x.1, p.lock x.1 && p.reveal x, p.lock x.1 && p.reveal x⟩ =
    bif p.lock x.1 then
      (bif p.reveal x then (1 + s.terms.initiatorPremium) * price s.market x
        else s.terms.rate - s.terms.collateral)
    else s.terms.rate
  cases p.lock x.1 with
  | false => exact initiator_declined _ _
  | true =>
    show initiatorPayoff s.terms (price s.market x) ⟨true, p.reveal x, p.reveal x⟩ =
      bif p.reveal x then (1 + s.terms.initiatorPremium) * price s.market x
        else s.terms.rate - s.terms.collateral
    cases p.reveal x with
    | false => exact initiator_abandoned _ _
    | true => exact initiator_completed _ _

/-- The swap completes on exactly the price paths on which the plan locks and
shows the secret: every state the plan reaches from a price path has the
plan's outcome for that path. -/
theorem plan_outcome (s : Setting) (θ : (arena s).Types) (p : Plan) (x : Moves)
    (h : (arena s).Hist) (reached : h ∈ (continued s θ (planned s p) x).support) :
    outcomeOf (History.current h) =
      ⟨p.lock x.1, p.lock x.1 && p.reveal x, p.lock x.1 && p.reveal x⟩ := by
  rw [pure_reaches s θ (planned s p) (planMove p) (fun _ => rfl) x h reached, plan_play p x]
  rfl

/-- The probability that the swap completes under a plan. -/
def completionChance (k : Market) (p : Plan) : ℝ :=
  expect k (fun x => bif p.lock x.1 && p.reveal x then 1 else 0)

/-- The initiator's payoff under a plan. -/
theorem plan_initiator_payoff (s : Setting) (θ : (arena s).Types) (p : Plan) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 =
      expect s.market (planInitiator s.terms s.market p) :=
  (pure_payoff s θ (planned s p) (planMove p) (fun _ => rfl) 0).trans
    (congrArg (expect s.market) (funext (plan_worth_initiator s p)))

/-- For every plan and first price move, the average of the participant's plan payoff over the
second move is the participant's value after that first move. -/
theorem half_value (t : Terms) (k : Market) (p : Plan) (rise : Bool) :
    k.chance * planParticipant t k p (rise, true) +
        (1 - k.chance) * planParticipant t k p (rise, false) =
      participantValue t k p rise := by
  show k.chance * (bif p.lock rise then lockAt t k p (rise, true) else price k (rise, true)) +
      (1 - k.chance) *
        (bif p.lock rise then lockAt t k p (rise, false) else price k (rise, false)) =
    bif p.lock rise then lockValue t k p rise else keepValue k rise
  cases p.lock rise with
  | false =>
    show k.chance * (k.start * factor k rise * k.up) +
        (1 - k.chance) * (k.start * factor k rise * k.down) =
      k.start * factor k rise * (k.chance * k.up + (1 - k.chance) * k.down)
    ring
  | true => rfl

/-- The participant's payoff under a plan: the average over the first price
move of what the plan gives it after that move. -/
theorem plan_participant_payoff (s : Setting) (θ : (arena s).Types) (p : Plan) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 =
      s.market.chance * participantValue s.terms s.market p true +
        (1 - s.market.chance) * participantValue s.terms s.market p false := by
  have value := (pure_payoff s θ (planned s p) (planMove p) (fun _ => rfl) 1).trans
    (congrArg (expect s.market) (funext (plan_worth_participant s p)))
  rw [value, expect_eq, ← half_value s.terms s.market p true,
    ← half_value s.terms s.market p false]
  ring

/-- Against an initiator that follows a plan, on every price path the most a participant that
locked can end with is what locking is worth on that path under the plan. -/
theorem plan_best_locked (t : Terms) (k : Market) (p : Plan) (x : Moves) :
    best t k (planMove p 0) x true = lockAt t k p x := by
  rcases x with ⟨first, second⟩
  show max (participantPayoff t (price k (first, second))
        ⟨true, p.reveal (first, second), true⟩)
      (participantPayoff t (price k (first, second))
        ⟨true, p.reveal (first, second), false⟩) =
    bif p.reveal (first, second) then (1 + t.participantPremium) * t.rate
      else price k (first, second) + t.collateral
  cases p.reveal (first, second) with
  | false =>
    have unused : participantPayoff t (price k (first, second)) ⟨true, false, true⟩ =
        price k (first, second) + t.collateral := by
      show price k (first, second) + (0 : ℝ) + t.collateral =
        price k (first, second) + t.collateral
      ring
    show max (participantPayoff t (price k (first, second)) ⟨true, false, true⟩)
      (participantPayoff t (price k (first, second)) abandoned) =
        price k (first, second) + t.collateral
    rw [unused, participant_abandoned, max_self]
  | true =>
    have lost : participantPayoff t (price k (first, second)) ⟨true, true, false⟩ = 0 := by
      show (0 : ℝ) + 0 + 0 = 0
      norm_num
    show max (participantPayoff t (price k (first, second)) completed)
      (participantPayoff t (price k (first, second)) ⟨true, true, false⟩) =
        (1 + t.participantPremium) * t.rate
    rw [participant_completed, lost]
    exact max_eq_left
      (mul_nonneg (by linarith [t.participantPremium_nonneg]) t.rate_nonneg)

/-- Against an initiator that follows a plan, on every price path a participant that kept its
token ends with at most the final price. -/
theorem plan_best_kept (t : Terms) (k : Market) (p : Plan) (x : Moves) :
    best t k (planMove p 0) x false = price k x := by
  have unused : participantPayoff t (price k x) ⟨false, false, true⟩ = price k x := by
    show price k x + (0 : ℝ) + 0 = price k x
    ring
  rcases x with ⟨first, second⟩
  show max (participantPayoff t (price k (first, second)) ⟨false, false, true⟩)
    (participantPayoff t (price k (first, second)) declined) = _
  rw [unused, participant_declined, max_self]

/-- Against an initiator that follows a plan, after either first price move locking is worth the
participant, in expectation over the second move, the plan's value of locking. -/
theorem plan_side_locked (t : Terms) (k : Market) (p : Plan) (rise : Bool) :
    side t k (planMove p 0) rise true = lockValue t k p rise := by
  show k.chance * best t k (planMove p 0) (rise, true) true +
      (1 - k.chance) * best t k (planMove p 0) (rise, false) true =
    k.chance * lockAt t k p (rise, true) + (1 - k.chance) * lockAt t k p (rise, false)
  rw [plan_best_locked, plan_best_locked]

/-- Against an initiator that follows a plan, after either first price move keeping its token is
worth the participant the expected final price. -/
theorem plan_side_kept (t : Terms) (k : Market) (p : Plan) (rise : Bool) :
    side t k (planMove p 0) rise false = keepValue k rise := by
  show k.chance * best t k (planMove p 0) (rise, true) false +
    (1 - k.chance) * best t k (planMove p 0) (rise, false) false = _
  rw [plan_best_kept, plan_best_kept]
  show k.chance * (k.start * factor k rise * k.up) +
      (1 - k.chance) * (k.start * factor k rise * k.down) =
    k.start * factor k rise * (k.chance * k.up + (1 - k.chance) * k.down)
  ring

/-- The initiator's decisions are right on every price path the plan locks on:
it shows the secret only where its premium price is at least the rate less the
collateral, and walks away only where it is at most that. -/
def InitiatorRight (t : Terms) (k : Market) (p : Plan) : Prop :=
  ∀ x, p.lock x.1 = true →
    (p.reveal x = true → t.rate - t.collateral ≤ (1 + t.initiatorPremium) * price k x) ∧
      (p.reveal x = false → (1 + t.initiatorPremium) * price k x ≤ t.rate - t.collateral)

/-- The participant's decisions are right in expectation over the second price
move: it locks only where locking is worth at least the expected price, and
keeps its token only where locking is worth at most that. -/
def ParticipantRight (t : Terms) (k : Market) (p : Plan) : Prop :=
  ∀ rise : Bool,
    (p.lock rise = true → keepValue k rise ≤ lockValue t k p rise) ∧
      (p.lock rise = false → lockValue t k p rise ≤ keepValue k rise)

/-- Against a participant that follows the plan, nothing the initiator does
with the secret beats the plan's decision where that decision is right. -/
theorem initiator_plan_bound (t : Terms) (P : ℝ) (locked reveal shown : Bool)
    (right : locked = true →
      (reveal = true → t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P) ∧
        (reveal = false → (1 + t.initiatorPremium) * P ≤ t.rate - t.collateral)) :
    initiatorPayoff t P ⟨locked, shown, shown⟩ ≤
      initiatorPayoff t P ⟨locked, locked && reveal, locked && reveal⟩ := by
  cases locked with
  | false =>
    show initiatorPayoff t P ⟨false, shown, shown⟩ ≤ initiatorPayoff t P declined
    rw [initiator_declined]
    cases shown with
    | false => exact le_of_eq (initiator_declined t P)
    | true =>
      show (0 : ℝ) + 0 - 0 ≤ t.rate
      linarith [t.rate_nonneg]
  | true =>
    show initiatorPayoff t P ⟨true, shown, shown⟩ ≤ initiatorPayoff t P ⟨true, reveal, reveal⟩
    cases reveal with
    | false =>
      cases shown with
      | false => exact le_refl _
      | true =>
        show initiatorPayoff t P completed ≤ initiatorPayoff t P abandoned
        rw [initiator_completed, initiator_abandoned]
        exact (right rfl).2 rfl
    | true =>
      cases shown with
      | false =>
        show initiatorPayoff t P abandoned ≤ initiatorPayoff t P completed
        rw [initiator_abandoned, initiator_completed]
        exact (right rfl).1 rfl
      | true => exact le_refl _

/-- Changing one player's strategy leaves the other's as it was. -/
theorem change_other_any (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    {i j : Fin 2} (other : j ≠ i) (τ : (arena s).Strategy i) :
    ((context s).game θ (environment s) (environment_mem s)).change σ i τ j = σ j := by
  first
    | exact @Function.update_of_ne _ _ _ _ _ other τ σ
    | simp [StrategicGame.change, other]

/-- Against a participant that follows the plan, no strategy gives the
initiator more than the plan when its decisions are right. -/
theorem initiator_plan_deviation (s : Setting) (θ : (arena s).Types) (p : Plan)
    (σ : (arena s).Profile) (participantFollows : σ 1 = planned s p 1)
    (right : InitiatorRight s.terms s.market p) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ 0 ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 := by
  have pointwise : ∀ x h, h ∈ (continued s θ σ x).support →
      worth s (History.current h) 0 ≤ worth s (play (planMove p) x) 0 := by
    intro x h reached
    obtain ⟨first, second, third, firstSupport, _, thirdSupport, final⟩ :=
      continued_support s θ σ x h reached
    have locks : first 1 = p.lock x.1 := by
      have possible := firstSupport 1
      rw [participantFollows, see_deal] at possible
      exact (PMF.mem_support_pure_iff _ _).mp possible
    have uses : third 1 = second 0 := by
      have possible := thirdSupport 1
      rw [participantFollows] at possible
      exact (PMF.mem_support_pure_iff _ _).mp possible
    rw [final, worth_initiator_final, locks, uses, plan_play p x, worth_initiator_board]
    exact initiator_plan_bound s.terms (price s.market x) (p.lock x.1) (p.reveal x)
      (second 0) (right x)
  have bound := deviation_bound s θ σ 0 (fun x => worth s (play (planMove p) x) 0) pointwise
  have planValue := pure_payoff s θ (planned s p) (planMove p) (fun _ => rfl) 0
  exact bound.trans (le_of_eq planValue.symm)

/-- In a plan whose decisions for the participant are right, the participant's value after either
first price move is the larger of what locking and what keeping are worth. -/
theorem value_is_max (t : Terms) (k : Market) (p : Plan) (right : ParticipantRight t k p)
    (rise : Bool) :
    max (lockValue t k p rise) (keepValue k rise) = participantValue t k p rise := by
  show max (lockValue t k p rise) (keepValue k rise) =
    bif p.lock rise then lockValue t k p rise else keepValue k rise
  cases decision : p.lock rise with
  | false => exact max_eq_right ((right rise).2 decision)
  | true => exact max_eq_left ((right rise).1 decision)

/-- Against an initiator that follows the plan, no strategy gives the
participant more than the plan when its decisions are right. -/
theorem participant_plan_deviation (s : Setting) (θ : (arena s).Types) (p : Plan)
    (σ : (arena s).Profile) (initiatorFollows : σ 0 = planned s p 0)
    (right : ParticipantRight s.terms s.market p) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ 1 ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 := by
  have bound := participant_expected_bound s θ σ (planMove p) initiatorFollows
  rw [plan_side_locked, plan_side_locked, plan_side_kept, plan_side_kept,
    value_is_max s.terms s.market p right true,
    value_is_max s.terms s.market p right false] at bound
  rw [plan_participant_payoff]
  exact bound

/-- A plan in which each decision is right given what is then known is a Nash
profile of the arena's game. -/
theorem plan_nash (s : Setting) (θ : (arena s).Types) (p : Plan)
    (initiatorRight : InitiatorRight s.terms s.market p)
    (participantRight : ParticipantRight s.terms s.market p) :
    ((context s).game θ (environment s) (environment_mem s)).Nash (planned s p) := by
  have both : ∀ i : Fin 2, ∀ τ : (arena s).Strategy i,
      ((context s).game θ (environment s) (environment_mem s)).payoff
        (((context s).game θ (environment s) (environment_mem s)).change
          (planned s p) i τ) i ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · intro τ
      exact initiator_plan_deviation s θ p _
        (change_other_any s θ (planned s p) (show (1 : Fin 2) ≠ 0 by decide) τ)
        initiatorRight
    · intro τ
      exact participant_plan_deviation s θ p _
        (change_other_any s θ (planned s p) (show (0 : Fin 2) ≠ 1 by decide) τ)
        participantRight
  exact both

/-- A participant whose plan is right never does worse, in expectation, than
keeping its token: its payoff is at least the expected final price. -/
theorem participant_no_worse (s : Setting) (θ : (arena s).Types) (p : Plan)
    (right : ParticipantRight s.terms s.market p) :
    s.market.start * drift s.market * drift s.market ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 1 := by
  have above : ∀ rise : Bool, keepValue s.market rise ≤
      participantValue s.terms s.market p rise := by
    intro rise
    rw [← value_is_max s.terms s.market p right rise]
    exact le_max_right _ _
  have rises := mul_le_mul_of_nonneg_left (above true) s.market.chance_nonneg
  have falls := mul_le_mul_of_nonneg_left (above false)
    (show (0 : ℝ) ≤ 1 - s.market.chance by linarith [s.market.chance_le_one])
  have average : s.market.chance * keepValue s.market true +
      (1 - s.market.chance) * keepValue s.market false =
      s.market.start * drift s.market * drift s.market := by
    show s.market.chance * (s.market.start * s.market.up *
          (s.market.chance * s.market.up + (1 - s.market.chance) * s.market.down)) +
        (1 - s.market.chance) * (s.market.start * s.market.down *
          (s.market.chance * s.market.up + (1 - s.market.chance) * s.market.down)) =
      s.market.start * (s.market.chance * s.market.up + (1 - s.market.chance) * s.market.down) *
        (s.market.chance * s.market.up + (1 - s.market.chance) * s.market.down)
    ring
  rw [plan_participant_payoff]
  linarith

/-- A quantity that is at least `m` on every price path is at least `m` in
expectation. -/
theorem expect_ge (k : Market) (f : Moves → ℝ) (m : ℝ) (each : ∀ x, m ≤ f x) :
    m ≤ expect k f := by
  have rest : (0 : ℝ) ≤ 1 - k.chance := by linarith [k.chance_le_one]
  have both := mul_le_mul_of_nonneg_left (each (true, true))
    (mul_nonneg k.chance_nonneg k.chance_nonneg)
  have riseFall := mul_le_mul_of_nonneg_left (each (true, false))
    (mul_nonneg k.chance_nonneg rest)
  have fallRise := mul_le_mul_of_nonneg_left (each (false, true))
    (mul_nonneg rest k.chance_nonneg)
  have neither := mul_le_mul_of_nonneg_left (each (false, false)) (mul_nonneg rest rest)
  rw [expect_eq]
  linarith

/-- With no collateral, an initiator whose plan is right never does worse than
keeping its tokens: the choice of walking away costs it nothing. -/
theorem initiator_no_worse (s : Setting) (θ : (arena s).Types) (p : Plan)
    (bare : s.terms.collateral = 0) (right : InitiatorRight s.terms s.market p) :
    s.terms.rate ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (planned s p) 0 := by
  have each : ∀ x, s.terms.rate ≤ planInitiator s.terms s.market p x := by
    intro x
    show s.terms.rate ≤ bif p.lock x.1 then
      (bif p.reveal x then (1 + s.terms.initiatorPremium) * price s.market x
        else s.terms.rate - s.terms.collateral)
      else s.terms.rate
    cases decision : p.lock x.1 with
    | false => exact le_refl _
    | true =>
      show s.terms.rate ≤ bif p.reveal x then (1 + s.terms.initiatorPremium) * price s.market x
        else s.terms.rate - s.terms.collateral
      cases shows : p.reveal x with
      | false =>
        show s.terms.rate ≤ s.terms.rate - s.terms.collateral
        linarith
      | true =>
        have covered := ((right x) decision).1 shows
        show s.terms.rate ≤ (1 + s.terms.initiatorPremium) * price s.market x
        linarith
  rw [plan_initiator_payoff]
  exact expect_ge s.market _ _ each

end Dovetail.Finance.Swap
