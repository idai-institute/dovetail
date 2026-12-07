import Dovetail.Finance.Swap.Equilibrium

/-! A hashed timelock swap: the participant's decision in expectation.

`Equilibrium` shows that honest play is a Nash profile when the price is never
above the participant's premium rate, and that it is not when the expected
price after a rise is above it. Between the two nothing was proved, because the
participant decides whether to lock after the first price move and before the
second: what matters to it is the expected final price, not every final price.

This file closes the gap. The execution is split once more, at the players'
first moves. Those moves are drawn from a law that depends on the first price
move only, since nothing else is then in view. Whatever the participant's
strategy, its payoff is therefore at most the average, over the first price
move, of the better of two amounts: what locking is worth in expectation over
the second move, and what keeping its token is worth in expectation.

Results:

* against an initiator that follows any deterministic rule, that bound on the
  participant's payoff, for arbitrary strategies, randomised or not;
* against an honest initiator, no strategy beats honest play for the
  participant when the expected price after a rise is at most its premium rate;
* so honest play is a Nash profile when, in addition, the initiator's premium
  on every final price is at least the rate less the collateral;
* and, when a rise and a fall are both possible, honest play is a Nash profile
  exactly when the initiator's premium on the lowest price is at least the rate
  less the collateral and the expected price after a rise is at most the
  participant's premium rate. -/
noncomputable section
namespace Dovetail.Finance.Swap
open scoped BigOperators
set_option maxRecDepth 8192

/-- What is in view before anyone has moved: the first price move and nothing else. -/
def firstSight (rise : Bool) : Sight := (0, rise, false, false, false, false)

/-- At the start of play, what the players see is the first price move and nothing else: the
second move is hidden and nothing is locked, shown or used. -/
theorem see_deal (x : Moves) : see (deal x) = firstSight x.1 := by
  rcases x with ⟨first, second⟩
  rfl

/-- What is in view after the first round. -/
theorem see_first (x : Moves) (a : Fin 2 → Bool) :
    see (advance (deal x) a) = (1, x.1, x.2, a 1, false, false) := by
  rcases x with ⟨first, second⟩
  rfl

/-- The law of the two players' moves in the first round. It depends on the
first price move only. -/
def firstLaw (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile) (rise : Bool) :
    PMF (Fin 2 → Bool) :=
  independent (fun j => σ j (θ j) (firstSight rise))

/-- The history after the first round. -/
def afterFirst (s : Setting) (x : Moves) (a : Fin 2 → Bool) : (arena s).Hist :=
  History.advance (History.start (deal x)) () a (advance (deal x) a, [])

/-- The last two rounds, from given price moves and first-round moves. -/
def later (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile) (x : Moves)
    (a : Fin 2 → Bool) : PMF (arena s).Hist :=
  ((arena s).next θ σ (environment s) (afterFirst s x a)).bind
    ((arena s).next θ σ (environment s))

/-- For every profile and price path, the first round of the arena draws the two players' moves
from a law that depends on the first price move only, and then advances the board by those moves. -/
theorem first_round (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile) (x : Moves) :
    (arena s).next θ σ (environment s) (History.start (deal x)) =
      (firstLaw s θ σ x.1).bind (fun a => PMF.pure (afterFirst s x a)) := by
  rcases x with ⟨first, second⟩
  show ((PMF.pure ()).bind fun e =>
      (independent (fun j => σ j (θ j) (firstSight first))).bind fun a =>
        (PMF.pure ((advance (deal (first, second)) a, ([] : List Unit)))).map
          (History.advance (History.start (deal (first, second))) e a)) = _
  simp only [PMF.pure_bind, PMF.pure_map]
  rfl

/-- The three rounds are a mixture over the first-round moves. -/
theorem continued_first (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (x : Moves) : continued s θ σ x = (firstLaw s θ σ x.1).bind (later s θ σ x) := by
  show ((arena s).next θ σ (environment s) (History.start (deal x))).bind (fun h1 =>
    ((arena s).next θ σ (environment s) h1).bind ((arena s).next θ σ (environment s))) = _
  rw [first_round s θ σ x, PMF.bind_bind]
  simp only [PMF.pure_bind]
  rfl

/-- The last two rounds under any profile: two rounds of moves, each possible
for its player given what was then in view. -/
theorem later_support (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (x : Moves) (a : Fin 2 → Bool) (h : (arena s).Hist)
    (reached : h ∈ (later s θ σ x a).support) :
    ∃ second third : Fin 2 → Bool,
      (∀ j, second j ∈ (σ j (θ j) (see (advance (deal x) a))).support) ∧
      (∀ j, third j ∈ (σ j (θ j) (see (advance (advance (deal x) a) second))).support) ∧
      History.current h = advance (advance (advance (deal x) a) second) third := by
  obtain ⟨h2, reached2, reached3⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨second, secondSupport, secondState⟩ :=
    step_support s θ σ (afterFirst s x a) h2 reached2
  obtain ⟨third, thirdSupport, thirdState⟩ := step_support s θ σ h2 h reached3
  have stateOne : History.current (afterFirst s x a) = advance (deal x) a := rfl
  have stateTwo : History.current h2 = advance (advance (deal x) a) second := by
    rw [secondState, stateOne]
  refine ⟨second, third, ?_, ?_, ?_⟩
  · intro j
    have possible := secondSupport j
    rw [stateOne] at possible
    exact possible
  · intro j
    have possible := thirdSupport j
    rw [stateTwo] at possible
    exact possible
  · rw [thirdState, stateTwo]

/-- A bound on a player's utility in every state reachable from each pair of
price moves and each pair of first-round moves bounds its payoff by the
expectation, over the price moves, of the average of that bound over the
first-round moves. -/
theorem first_move_bound (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (i : Fin 2) (b : Moves → (Fin 2 → Bool) → ℝ)
    (pointwise : ∀ x a h, h ∈ (later s θ σ x a).support →
      worth s (History.current h) i ≤ b x a) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ i ≤
      expect s.market (fun x => ∑ a, ((firstLaw s θ σ x.1) a).toReal * b x a) := by
  have each : ∀ x : Moves, Summable
      (fun h => ((continued s θ σ x) h).toReal * worth s (History.current h) i) := fun x =>
    Probability.bounded_summable (continued s θ σ x)
      (fun h => worth s (History.current h) i) (ceiling s i)
      (fun h => worth_bounded s i (History.current h))
  have below : ∀ x : Moves, Probability.expectation (continued s θ σ x)
      (fun h => worth s (History.current h) i) (each x) ≤
        ∑ a, ((firstLaw s θ σ x.1) a).toReal * b x a := by
    intro x
    have eachInner : ∀ a : Fin 2 → Bool, Summable
        (fun h => ((later s θ σ x a) h).toReal * worth s (History.current h) i) := fun a =>
      Probability.bounded_summable (later s θ σ x a)
        (fun h => worth s (History.current h) i) (ceiling s i)
        (fun h => worth_bounded s i (History.current h))
    have belowInner : ∀ a : Fin 2 → Bool, Probability.expectation (later s θ σ x a)
        (fun h => worth s (History.current h) i) (eachInner a) ≤ b x a := fun a =>
      Probability.expectation_upper (later s θ σ x a)
        (fun h => worth s (History.current h) i) (eachInner a) (b x a) (pointwise x a)
    have wholeInner : Summable (fun h =>
        (((firstLaw s θ σ x.1).bind (later s θ σ x)) h).toReal *
          worth s (History.current h) i) :=
      Probability.bounded_summable ((firstLaw s θ σ x.1).bind (later s θ σ x))
        (fun h => worth s (History.current h) i) (ceiling s i)
        (fun h => worth_bounded s i (History.current h))
    have mixture := Probability.expectation_bind_fintype_le (firstLaw s θ σ x.1)
      (later s θ σ x) (fun h => worth s (History.current h) i) (b x) wholeInner eachInner
      belowInner
    show ∑' h, ((continued s θ σ x) h).toReal * worth s (History.current h) i ≤ _
    rw [continued_first s θ σ x]
    exact mixture
  have whole : Summable (fun h =>
      (((law s.market).bind (continued s θ σ)) h).toReal *
        worth s (History.current h) i) :=
    Probability.bounded_summable ((law s.market).bind (continued s θ σ))
      (fun h => worth s (History.current h) i) (ceiling s i)
      (fun h => worth_bounded s i (History.current h))
  have mixture := Probability.expectation_bind_fintype_le (law s.market)
    (continued s θ σ) (fun h => worth s (History.current h) i)
    (fun x => ∑ a, ((firstLaw s θ σ x.1) a).toReal * b x a) whole each below
  have left : ((context s).game θ (environment s) (environment_mem s)).payoff σ i ≤
      ∑ x, ((law s.market) x).toReal * ∑ a, ((firstLaw s θ σ x.1) a).toReal * b x a := by
    show ∑' h, (((arena s).run θ σ (environment s) 3) h).toReal *
      worth s (History.current h) i ≤ _
    rw [run_split s θ σ]
    exact mixture
  have same : ∑ x, ((law s.market) x).toReal * ∑ a, ((firstLaw s θ σ x.1) a).toReal * b x a =
      ∑ x, weight s.market x * ∑ a, ((firstLaw s θ σ x.1) a).toReal * b x a :=
    Finset.sum_congr rfl (fun x _ => by rw [law_toReal])
  exact left.trans (le_of_eq same)

/-- The weights of a law on a finite type add up to one. -/
theorem weights_sum {A : Type} [Fintype A] (p : PMF A) : ∑ a, (p a).toReal = 1 :=
  (hasSum_fintype (fun a => (p a).toReal)).unique (Probability.pmf_weights p)

/-- An average of amounts that are all at most `M` is at most `M`. -/
theorem average_le {A : Type} [Fintype A] (q : A → ℝ) (nonneg : ∀ a, 0 ≤ q a)
    (total : ∑ a, q a = 1) (g : A → ℝ) (M : ℝ) (each : ∀ a, g a ≤ M) :
    ∑ a, q a * g a ≤ M := by
  have bound : ∑ a, q a * g a ≤ ∑ a, q a * M :=
    Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (each a) (nonneg a))
  rw [← Finset.sum_mul, total, one_mul] at bound
  exact bound

/-- Whether an initiator following `rule` shows the secret, on a price path and
after the participant's decision to lock or not. -/
def shown (rule : Sight → Bool) (x : Moves) (locked : Bool) : Bool :=
  rule (1, x.1, x.2, locked, false, false)

/-- The most the participant can end with on a price path, after its decision
to lock or not, against an initiator following `rule`. -/
def best (t : Terms) (k : Market) (rule : Sight → Bool) (x : Moves) (locked : Bool) : ℝ :=
  max (participantPayoff t (price k x) ⟨locked, shown rule x locked, true⟩)
    (participantPayoff t (price k x) ⟨locked, shown rule x locked, false⟩)

/-- That amount in expectation over the second price move, after a first move. -/
def side (t : Terms) (k : Market) (rule : Sight → Bool) (rise locked : Bool) : ℝ :=
  k.chance * best t k rule (rise, true) locked +
    (1 - k.chance) * best t k rule (rise, false) locked

/-- The average over the first-round moves of what the participant can end
with on a price path. -/
def firstTotal (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (rule : Sight → Bool) (x : Moves) : ℝ :=
  ∑ a, ((firstLaw s θ σ x.1) a).toReal * best s.terms s.market rule x (a 1)

/-- After a first price move, the participant's first-round move is drawn
without sight of the second, so on average it can end with no more than the
better of locking and not locking, each in expectation over the second move. -/
theorem half_bound (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (rule : Sight → Bool) (rise : Bool) :
    s.market.chance * firstTotal s θ σ rule (rise, true) +
        (1 - s.market.chance) * firstTotal s θ σ rule (rise, false) ≤
      max (side s.terms s.market rule rise true) (side s.terms s.market rule rise false) := by
  have each : ∀ a : Fin 2 → Bool, side s.terms s.market rule rise (a 1) ≤
      max (side s.terms s.market rule rise true) (side s.terms s.market rule rise false) := by
    intro a
    cases a 1
    · exact le_max_right _ _
    · exact le_max_left _ _
  have merged : s.market.chance * firstTotal s θ σ rule (rise, true) +
      (1 - s.market.chance) * firstTotal s θ σ rule (rise, false) =
      ∑ a, ((firstLaw s θ σ rise) a).toReal * side s.terms s.market rule rise (a 1) := by
    show s.market.chance *
        (∑ a, ((firstLaw s θ σ rise) a).toReal *
          best s.terms s.market rule (rise, true) (a 1)) +
      (1 - s.market.chance) *
        (∑ a, ((firstLaw s θ σ rise) a).toReal *
          best s.terms s.market rule (rise, false) (a 1)) = _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    show s.market.chance *
        (((firstLaw s θ σ rise) a).toReal * best s.terms s.market rule (rise, true) (a 1)) +
      (1 - s.market.chance) *
        (((firstLaw s θ σ rise) a).toReal * best s.terms s.market rule (rise, false) (a 1)) =
      ((firstLaw s θ σ rise) a).toReal *
        (s.market.chance * best s.terms s.market rule (rise, true) (a 1) +
          (1 - s.market.chance) * best s.terms s.market rule (rise, false) (a 1))
    ring
  rw [merged]
  exact average_le (fun a => ((firstLaw s θ σ rise) a).toReal)
    (fun _ => ENNReal.toReal_nonneg) (weights_sum (firstLaw s θ σ rise)) _ _ each

/-- Against an initiator that follows a deterministic rule, no strategy gives
the participant more than the average, over the first price move, of the
better of locking and not locking in expectation over the second move. -/
theorem participant_expected_bound (s : Setting) (θ : (arena s).Types)
    (σ : (arena s).Profile) (move : Fin 2 → Sight → Bool)
    (follows : σ 0 = pureProfile s move 0) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ 1 ≤
      s.market.chance * max (side s.terms s.market (move 0) true true)
          (side s.terms s.market (move 0) true false) +
        (1 - s.market.chance) * max (side s.terms s.market (move 0) false true)
          (side s.terms s.market (move 0) false false) := by
  have pointwise : ∀ x a h, h ∈ (later s θ σ x a).support →
      worth s (History.current h) 1 ≤ best s.terms s.market (move 0) x (a 1) := by
    intro x a h reached
    obtain ⟨second, third, secondSupport, _, final⟩ := later_support s θ σ x a h reached
    have shows : second 0 = shown (move 0) x (a 1) := by
      have possible := secondSupport 0
      rw [follows, see_first] at possible
      exact (PMF.mem_support_pure_iff _ _).mp possible
    rw [final, worth_participant_final, shows]
    show participantPayoff s.terms (price s.market x)
        ⟨a 1, shown (move 0) x (a 1), third 1⟩ ≤
      max (participantPayoff s.terms (price s.market x) ⟨a 1, shown (move 0) x (a 1), true⟩)
        (participantPayoff s.terms (price s.market x) ⟨a 1, shown (move 0) x (a 1), false⟩)
    cases third 1
    · exact le_max_right _ _
    · exact le_max_left _ _
  have bound : ((context s).game θ (environment s) (environment_mem s)).payoff σ 1 ≤
      expect s.market (firstTotal s θ σ (move 0)) :=
    first_move_bound s θ σ 1 (fun x a => best s.terms s.market (move 0) x (a 1)) pointwise
  have rises := mul_le_mul_of_nonneg_left (half_bound s θ σ (move 0) true)
    s.market.chance_nonneg
  have falls := mul_le_mul_of_nonneg_left (half_bound s θ σ (move 0) false)
    (show (0 : ℝ) ≤ 1 - s.market.chance by linarith [s.market.chance_le_one])
  rw [expect_eq] at bound
  linarith

/-- Against an honest initiator, a participant that has locked ends with at
most its premium rate. -/
theorem honest_best_locked (t : Terms) (k : Market) (x : Moves) :
    best t k (honestMove 0) x true = (1 + t.participantPremium) * t.rate := by
  have lost : participantPayoff t (price k x) ⟨true, true, false⟩ = 0 := by
    show (0 : ℝ) + 0 + 0 = 0
    norm_num
  show max (participantPayoff t (price k x) completed)
    (participantPayoff t (price k x) ⟨true, true, false⟩) = _
  rw [participant_completed, lost]
  exact max_eq_left (mul_nonneg (by linarith [t.participantPremium_nonneg]) t.rate_nonneg)

/-- Against an honest initiator, a participant that has not locked ends with
its token. -/
theorem honest_best_kept (t : Terms) (k : Market) (x : Moves) :
    best t k (honestMove 0) x false = price k x := by
  have unused : participantPayoff t (price k x) ⟨false, false, true⟩ = price k x := by
    show price k x + (0 : ℝ) + 0 = price k x
    ring
  show max (participantPayoff t (price k x) ⟨false, false, true⟩)
    (participantPayoff t (price k x) declined) = _
  rw [unused, participant_declined, max_self]

/-- In every market, the expected factor of one price move is nonnegative. -/
theorem drift_nonneg (k : Market) : 0 ≤ drift k := by
  have rise := mul_nonneg k.chance_nonneg (lt_of_lt_of_le k.down_pos k.down_le_up).le
  have fall := mul_nonneg (show (0 : ℝ) ≤ 1 - k.chance by linarith [k.chance_le_one])
    k.down_pos.le
  show 0 ≤ k.chance * k.up + (1 - k.chance) * k.down
  linarith

/-- The expected final price after a first move. -/
theorem honest_side_kept (t : Terms) (k : Market) (rise : Bool) :
    side t k (honestMove 0) rise false = k.start * factor k rise * drift k := by
  show k.chance * best t k (honestMove 0) (rise, true) false +
    (1 - k.chance) * best t k (honestMove 0) (rise, false) false = _
  rw [honest_best_kept, honest_best_kept]
  show k.chance * (k.start * factor k rise * k.up) +
      (1 - k.chance) * (k.start * factor k rise * k.down) =
    k.start * factor k rise * (k.chance * k.up + (1 - k.chance) * k.down)
  ring

/-- Against an honest initiator, after either first price move, locking is worth the participant
its premium on the rate in expectation over the second move. -/
theorem honest_side_locked (t : Terms) (k : Market) (rise : Bool) :
    side t k (honestMove 0) rise true = (1 + t.participantPremium) * t.rate := by
  show k.chance * best t k (honestMove 0) (rise, true) true +
    (1 - k.chance) * best t k (honestMove 0) (rise, false) true = _
  rw [honest_best_locked, honest_best_locked]
  ring

/-- Against an honest initiator, no strategy gives the participant more than
honest play when the expected final price after a rise is at most its premium
rate. -/
theorem participant_expected_deviation (s : Setting) (θ : (arena s).Types)
    (σ : (arena s).Profile) (initiatorHonest : σ 0 = honest s 0)
    (upper : s.market.start * s.market.up * drift s.market ≤
      (1 + s.terms.participantPremium) * s.terms.rate) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ 1 ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) 1 := by
  have bound := participant_expected_bound s θ σ honestMove initiatorHonest
  have kept : ∀ rise : Bool, side s.terms s.market (honestMove 0) rise false ≤
      side s.terms s.market (honestMove 0) rise true := by
    intro rise
    rw [honest_side_kept, honest_side_locked]
    have lower : s.market.start * factor s.market rise ≤ s.market.start * s.market.up :=
      mul_le_mul_of_nonneg_left (factor_le s.market rise) s.market.start_pos.le
    have scaled := mul_le_mul_of_nonneg_right lower (drift_nonneg s.market)
    linarith
  rw [max_eq_left (kept true), max_eq_left (kept false), honest_side_locked,
    honest_side_locked] at bound
  rw [honest_participant_payoff]
  linarith

/-- Honest play is a Nash profile when each decision is right given what is
then known: the initiator's premium on every final price is at least the rate
less the collateral, and the expected final price after a rise is at most the
participant's premium rate. -/
theorem honest_nash_expected (s : Setting) (θ : (arena s).Types)
    (lower : ∀ x, s.terms.rate - s.terms.collateral ≤
      (1 + s.terms.initiatorPremium) * price s.market x)
    (upper : s.market.start * s.market.up * drift s.market ≤
      (1 + s.terms.participantPremium) * s.terms.rate) :
    ((context s).game θ (environment s) (environment_mem s)).Nash (honest s) := by
  have both : ∀ i : Fin 2, ∀ τ : (arena s).Strategy i,
      ((context s).game θ (environment s) (environment_mem s)).payoff
        (((context s).game θ (environment s) (environment_mem s)).change (honest s) i τ) i ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · intro τ
      exact initiator_deviation_bound s θ _
        (change_other s θ (show (1 : Fin 2) ≠ 0 by decide) τ) lower
    · intro τ
      exact participant_expected_deviation s θ _
        (change_other s θ (show (0 : Fin 2) ≠ 1 by decide) τ) upper
  exact both

/-- When a rise and a fall are both possible, honest play is a Nash profile
exactly when the initiator's premium on the lowest price is at least the rate
less the collateral and the expected final price after a rise is at most the
participant's premium rate. -/
theorem honest_nash_iff (s : Setting) (θ : (arena s).Types) (canRise : 0 < s.market.chance)
    (canFall : s.market.chance < 1) :
    ((context s).game θ (environment s) (environment_mem s)).Nash (honest s) ↔
      (s.terms.rate - s.terms.collateral ≤
          (1 + s.terms.initiatorPremium) *
            (s.market.start * s.market.down * s.market.down)) ∧
        s.market.start * s.market.up * drift s.market ≤
          (1 + s.terms.participantPremium) * s.terms.rate := by
  constructor
  · intro nash
    refine ⟨?_, ?_⟩
    · by_contra short
      exact initiator_option_breaks s θ canFall (not_le.mp short) nash
    · by_contra over
      exact participant_option_breaks s θ canRise (not_le.mp over) nash
  · rintro ⟨lowest, upper⟩
    have covers : ∀ x, s.terms.rate - s.terms.collateral ≤
        (1 + s.terms.initiatorPremium) * price s.market x :=
      (collateral_covers_iff s.market s.terms).mpr (by linarith)
    exact honest_nash_expected s θ covers upper

end Dovetail.Finance.Swap
