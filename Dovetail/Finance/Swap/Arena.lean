import Dovetail.Finance.Swap.Payoff
import Dovetail.TapeExpectation
import Dovetail.OperationalContext
import Dovetail.IndependentLaws
import Mathlib.Data.Fintype.Prod

/-! An arena for a hashed timelock swap with a moving price.

Player zero is the initiator and player one the participant. The initiator has
already locked its tokens and any collateral. The two price moves are drawn at
the start; the first is in view from the beginning and the second from the
second round on.

* Round one: the participant decides whether to lock its token.
* Round two: the initiator decides whether to show the secret.
* Round three: the participant decides whether to use the secret.

The contract's rules are in the payoffs of `Payoff`: showing the secret takes
the participant's token only if it is locked, using the secret takes the
initiator's tokens only if it was shown, and everything else returns to its
owner. A move made out of turn has no effect.

This file gives the arena and its context; what three rounds can reach under
any profile; the execution as a mixture over the price moves; the exact payoff
of any profile in which both players follow deterministic rules; the outcome
and payoffs of honest play; and safety against an arbitrary counterparty. -/
noncomputable section
namespace Dovetail.Finance.Swap
open scoped BigOperators
set_option maxRecDepth 8192

/-- The terms of the swap and the behaviour of the price. -/
structure Setting where
  terms : Terms
  market : Market

/-- The state: the price moves, the round, and whether the participant has
locked, the initiator has shown the secret, and the participant has used it. -/
abbrev Board := Moves × Fin 4 × Bool × Bool × Bool

/-- What both players see: the round, the first price move, the second once it
has happened, and the three public facts about the contracts. -/
abbrev Sight := Fin 4 × Bool × Bool × Bool × Bool × Bool

def roundIn (sight : Sight) : Fin 4 := sight.1

def lockedIn (sight : Sight) : Bool := sight.2.2.2.1

def revealedIn (sight : Sight) : Bool := sight.2.2.2.2.1

def deal (x : Moves) : Board := (x, 0, false, false, false)

def see : Board → Sight
  | (x, round, locked, revealed, claimed) =>
    (round, x.1, decide (round ≠ 0) && x.2, locked, revealed, claimed)

/-- One round. Only the player whose turn it is has any effect. -/
def advance : Board → (Fin 2 → Bool) → Board
  | (x, round, locked, revealed, claimed), actions =>
    if round = 0 then (x, 1, actions 1, revealed, claimed)
    else if round = 1 then (x, 2, locked, actions 0, claimed)
    else if round = 2 then (x, 3, locked, revealed, actions 1)
    else (x, round, locked, revealed, claimed)

def outcomeOf (board : Board) : Outcome := ⟨board.2.2.1, board.2.2.2.1, board.2.2.2.2⟩

abbrev arena (s : Setting) : Arena 2 where
  State := Board
  Event := Unit
  Action := fun _ => Bool
  EnvAction := Unit
  PrivateType := fun _ => Unit
  View := fun _ => Sight
  EnvView := Unit
  initial _ := (law s.market).map deal
  step board _ actions := PMF.pure (advance board actions, [])
  observe _ h := see (History.current h)
  envObserve _ := ()

def environment (s : Setting) : (arena s).Environment := fun _ => PMF.pure ()

/-- A player's utility from a state, at the price the two moves give. -/
def worth (s : Setting) (board : Board) (i : Fin 2) : ℝ :=
  if i = 0 then initiatorPayoff s.terms (price s.market board.1) (outcomeOf board)
  else participantPayoff s.terms (price s.market board.1) (outcomeOf board)

def ceiling (s : Setting) (i : Fin 2) : ℝ := ∑ board : Board, |worth s board i|

/-- For every setting, player and board, the absolute value of the player's payoff is at most the
arena's ceiling for that player. -/
theorem worth_bounded (s : Setting) (i : Fin 2) (board : Board) :
    |worth s board i| ≤ ceiling s i :=
  Finset.single_le_sum (f := fun board : Board => |worth s board i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ board)

def context (s : Setting) : OperationalContext (arena s) where
  prior := PMF.pure (fun _ => ())
  environments := {environment s}
  environments_nonempty := ⟨environment s, rfl⟩
  horizon := 3
  utility := fun _ h i => worth s (History.current h) i
  outside := fun _ _ => 0
  integrable := fun θ σ η _ i =>
    Probability.bounded_summable ((arena s).run θ σ η 3)
      (fun h => worth s (History.current h) i) (ceiling s i)
      (fun h => worth_bounded s i (History.current h))

/-- The environment of a setting is one of the environments of the setting's operational context. -/
theorem environment_mem (s : Setting) : environment s ∈ (context s).environments := rfl

/-- One round under any profile: the new state comes from the old one by a
round of moves, each of which its player's strategy can make. -/
theorem step_support (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (h h' : (arena s).Hist)
    (reached : h' ∈ ((arena s).next θ σ (environment s) h).support) :
    ∃ actions : Fin 2 → Bool,
      (∀ j, actions j ∈ (σ j (θ j) (see (History.current h))).support) ∧
        History.current h' = advance (History.current h) actions := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨a, ha, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  have settled : out ∈ (PMF.pure
      ((advance (History.current h) a, ([] : List Unit)))).support := ho
  have landed : out = (advance (History.current h) a, []) :=
    (PMF.mem_support_pure_iff _ _).mp settled
  refine ⟨a, ?_, ?_⟩
  · intro j
    exact independent_support _ a ha j
  · rw [landed] <;> rfl

/-- The three rounds played from given price moves, under any profile. -/
def continued (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile) (x : Moves) :
    PMF (arena s).Hist :=
  ((arena s).next θ σ (environment s) (History.start (deal x))).bind fun h1 =>
    ((arena s).next θ σ (environment s) h1).bind ((arena s).next θ σ (environment s))

/-- Under any profile the execution is a mixture over the price moves. -/
theorem run_split (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile) :
    (arena s).run θ σ (environment s) 3 = (law s.market).bind (continued s θ σ) := by
  show (((((law s.market).map deal).map History.start).bind
      ((arena s).next θ σ (environment s))).bind
      ((arena s).next θ σ (environment s))).bind
      ((arena s).next θ σ (environment s)) = _
  rw [PMF.map_comp, PMF.bind_map, PMF.bind_bind, PMF.bind_bind] <;> rfl

/-- Three rounds from given price moves under any profile: three rounds of
moves, each possible for its player given what was then in view. -/
theorem continued_support (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (x : Moves) (h : (arena s).Hist) (reached : h ∈ (continued s θ σ x).support) :
    ∃ first second third : Fin 2 → Bool,
      (∀ j, first j ∈ (σ j (θ j) (see (deal x))).support) ∧
      (∀ j, second j ∈ (σ j (θ j) (see (advance (deal x) first))).support) ∧
      (∀ j, third j ∈
        (σ j (θ j) (see (advance (advance (deal x) first) second))).support) ∧
      History.current h = advance (advance (advance (deal x) first) second) third := by
  obtain ⟨h1, reached1, rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨h2, reached2, reached3⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  obtain ⟨first, firstSupport, firstState⟩ := step_support s θ σ _ h1 reached1
  obtain ⟨second, secondSupport, secondState⟩ := step_support s θ σ h1 h2 reached2
  obtain ⟨third, thirdSupport, thirdState⟩ := step_support s θ σ h2 h reached3
  have stateOne : History.current h1 = advance (deal x) first := firstState
  have stateTwo : History.current h2 = advance (advance (deal x) first) second := by
    rw [secondState, stateOne]
  refine ⟨first, second, third, ?_, ?_, ?_, ?_⟩
  · intro j
    exact firstSupport j
  · intro j
    have possible := secondSupport j
    rw [stateOne] at possible
    exact possible
  · intro j
    have possible := thirdSupport j
    rw [stateTwo] at possible
    exact possible
  · rw [thirdState, stateTwo]

/-- The outcome after three rounds: the participant's first move, the
initiator's second and the participant's third. -/
theorem outcome_final (x : Moves) (first second third : Fin 2 → Bool) :
    outcomeOf (advance (advance (advance (deal x) first) second) third) =
      ⟨first 1, second 0, third 1⟩ := rfl

/-- Three rounds of play, whatever the players do in each, leave the price moves that were dealt
unchanged. -/
theorem moves_final (x : Moves) (first second third : Fin 2 → Bool) :
    (advance (advance (advance (deal x) first) second) third).1 = x := rfl

/-- A profile in which each player follows a deterministic rule. -/
def pureProfile (s : Setting) (move : Fin 2 → Sight → Bool) : (arena s).Profile :=
  fun j _ sight => PMF.pure (move j sight)

def stepWith (move : Fin 2 → Sight → Bool) (board : Board) : Board :=
  advance board (fun j => move j (see board))

/-- The final state when both players follow deterministic rules. -/
def play (move : Fin 2 → Sight → Bool) (x : Moves) : Board :=
  stepWith move (stepWith move (stepWith move (deal x)))

/-- If both players follow deterministic rules, the price moves decide the final state. -/
theorem pure_reaches (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (move : Fin 2 → Sight → Bool) (follows : ∀ j, σ j = pureProfile s move j) (x : Moves)
    (h : (arena s).Hist) (reached : h ∈ (continued s θ σ x).support) :
    History.current h = play move x := by
  obtain ⟨first, second, third, firstSupport, secondSupport, thirdSupport, final⟩ :=
    continued_support s θ σ x h reached
  have one : first = fun j => move j (see (deal x)) := by
    funext j
    have possible := firstSupport j
    rw [follows j] at possible
    exact (PMF.mem_support_pure_iff _ _).mp possible
  have two : second = fun j => move j (see (advance (deal x) first)) := by
    funext j
    have possible := secondSupport j
    rw [follows j] at possible
    exact (PMF.mem_support_pure_iff _ _).mp possible
  have three : third =
      fun j => move j (see (advance (advance (deal x) first) second)) := by
    funext j
    have possible := thirdSupport j
    rw [follows j] at possible
    exact (PMF.mem_support_pure_iff _ _).mp possible
  rw [final, three, two, one] <;> rfl

/-- The exact payoff of a profile in which both players follow deterministic
rules: the expectation, over the price moves, of the utility of the final state. -/
theorem pure_payoff (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (move : Fin 2 → Sight → Bool) (follows : ∀ j, σ j = pureProfile s move j) (i : Fin 2) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ i =
      expect s.market (fun x => worth s (play move x) i) := by
  have each : ∀ x : Moves, HasSum
      (fun h => ((continued s θ σ x) h).toReal * worth s (History.current h) i)
      (worth s (play move x) i) := by
    intro x
    have summable : Summable
        (fun h => ((continued s θ σ x) h).toReal * worth s (History.current h) i) :=
      Probability.bounded_summable (continued s θ σ x)
        (fun h => worth s (History.current h) i) (ceiling s i)
        (fun h => worth_bounded s i (History.current h))
    have constant : ∀ h ∈ (continued s θ σ x).support,
        worth s (History.current h) i = worth s (play move x) i := by
      intro h reached
      rw [pure_reaches s θ σ move follows x h reached]
    exact summable.hasSum_iff.mpr
      (Probability.expectation_of_constant_support (continued s θ σ x)
        (fun h => worth s (History.current h) i) summable (worth s (play move x) i) constant)
  have total := Probability.bind_fintype_hasSum (law s.market) (continued s θ σ)
    (fun h => worth s (History.current h) i) (fun x => worth s (play move x) i) each
  show ∑' h, (((arena s).run θ σ (environment s) 3) h).toReal *
    worth s (History.current h) i = _
  rw [run_split s θ σ]
  refine total.tsum_eq.trans ?_
  show ∑ x, ((law s.market) x).toReal * worth s (play move x) i =
    ∑ x, weight s.market x * worth s (play move x) i
  exact Finset.sum_congr rfl (fun x _ => by rw [law_toReal])

/-- The honest rule. The participant locks in the first round and uses the
secret in the third if it has been shown; the initiator shows the secret in the
second round if the participant has locked. -/
def honestMove (j : Fin 2) : Sight → Bool
  | (round, _, _, locked, revealed, _) =>
    if j = 0 then decide (round = 1) && locked
    else decide (round = 0) || (decide (round = 2) && revealed)

def honest (s : Setting) : (arena s).Profile := pureProfile s honestMove

/-- Under honest play the swap completes whatever the price does. -/
theorem honest_play : ∀ x : Moves, play honestMove x = (x, 3, true, true, true) := by
  decide +kernel

/-- On every price path, honest play gives the initiator the payoff of a completed swap at the
final price. -/
theorem honest_worth_initiator (s : Setting) (x : Moves) :
    worth s (play honestMove x) 0 =
      initiatorPayoff s.terms (price s.market x) completed := by
  rw [honest_play x]
  exact ite_eq_left rfl

/-- On every price path, honest play gives the participant the payoff of a completed swap at the
final price. -/
theorem honest_worth_participant (s : Setting) (x : Moves) :
    worth s (play honestMove x) 1 =
      participantPayoff s.terms (price s.market x) completed := by
  rw [honest_play x]
  exact ite_eq_right (by decide)

/-- The initiator's payoff from honest play: its premium on the expected price. -/
theorem honest_initiator_payoff (s : Setting) (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) 0 =
      (1 + s.terms.initiatorPremium) * (s.market.start * drift s.market * drift s.market) := by
  have same : (fun x => worth s (play honestMove x) 0) =
      fun x => initiatorPayoff s.terms (price s.market x) completed :=
    funext (honest_worth_initiator s)
  rw [pure_payoff s θ (honest s) honestMove (fun _ => rfl) 0, same, initiator_expected]

/-- The participant's payoff from honest play: its premium on the agreed rate. -/
theorem honest_participant_payoff (s : Setting) (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) 1 =
      (1 + s.terms.participantPremium) * s.terms.rate := by
  have same : (fun x => worth s (play honestMove x) 1) =
      fun x => participantPayoff s.terms (price s.market x) completed :=
    funext (honest_worth_participant s)
  rw [pure_payoff s θ (honest s) honestMove (fun _ => rfl) 1, same, participant_expected]

/-- Every history three rounds can reach belongs to some price moves. -/
theorem run_support (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (h : (arena s).Hist) (reached : h ∈ ((arena s).run θ σ (environment s) 3).support) :
    ∃ x : Moves, h ∈ (continued s θ σ x).support := by
  rw [run_split s θ σ] at reached
  obtain ⟨x, _, inside⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  exact ⟨x, inside⟩

/-- Safety for the initiator. If it never shows the secret while the
participant has not locked, it never ends with neither token, whatever the
participant does. -/
theorem initiator_safe_against_any (s : Setting) (θ : (arena s).Types)
    (σ : (arena s).Profile)
    (conforming : ∀ sight : Sight, lockedIn sight = false → σ 0 (θ 0) sight = PMF.pure false)
    (h : (arena s).Hist) (reached : h ∈ ((arena s).run θ σ (environment s) 3).support) :
    initiatorKeeps (outcomeOf (History.current h)) = true ∨
      initiatorGets (outcomeOf (History.current h)) = true := by
  obtain ⟨x, inside⟩ := run_support s θ σ h reached
  obtain ⟨first, second, third, _, secondSupport, _, final⟩ :=
    continued_support s θ σ x h inside
  rw [final, outcome_final]
  apply initiator_safe
  intro shown
  show first 1 = true
  by_contra notLocked
  have unlocked : first 1 = false := Bool.eq_false_iff.mpr notLocked
  have quiet := conforming (see (advance (deal x) first)) unlocked
  have possible := secondSupport 0
  rw [quiet] at possible
  have silent : second 0 = false := (PMF.mem_support_pure_iff _ _).mp possible
  have spoken : second 0 = true := shown
  rw [silent] at spoken
  exact Bool.false_ne_true spoken

/-- Safety for the participant. If it uses the secret whenever it has been
shown, it never ends with neither token, whatever the initiator does. -/
theorem participant_safe_against_any (s : Setting) (θ : (arena s).Types)
    (σ : (arena s).Profile)
    (conforming : ∀ sight : Sight, roundIn sight = 2 → revealedIn sight = true →
      σ 1 (θ 1) sight = PMF.pure true)
    (h : (arena s).Hist) (reached : h ∈ ((arena s).run θ σ (environment s) 3).support) :
    participantKeeps (outcomeOf (History.current h)) = true ∨
      participantGets (outcomeOf (History.current h)) = true := by
  obtain ⟨x, inside⟩ := run_support s θ σ h reached
  obtain ⟨first, second, third, _, _, thirdSupport, final⟩ :=
    continued_support s θ σ x h inside
  rw [final, outcome_final]
  apply participant_safe
  intro shown
  have spoken : second 0 = true := shown
  have always := conforming (see (advance (advance (deal x) first) second)) rfl spoken
  have possible := thirdSupport 1
  rw [always] at possible
  exact (PMF.mem_support_pure_iff _ _).mp possible

end Dovetail.Finance.Swap
