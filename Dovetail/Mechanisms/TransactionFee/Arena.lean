import Dovetail.Mechanisms.TransactionFee.Dominant
import Dovetail.OperationalContext
import Dovetail.BoundedUtility
import Dovetail.IndependentLaws
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Cast.Order.Ring

/-! An arena for one block under the burned base fee with tips.

There are `m` players. One of them is the block producer and the others are
users. In the first round every user places a bid; in the second the producer,
having seen the bids, submits a block. Every player has the same kind of move,
a bid, a block or a pass, and a move that makes no sense for the player or the
round counts as no bid or as an empty block. A submitted block that is not
feasible for the recorded bids is replaced by the empty block.

Amounts are whole numbers and a bid is at most a fixed limit. A user's private
type is its value, also at most the limit. Bounded amounts are what make every
player's expected utility defined under every strategy, including strategies
that randomise.

The recorded bids and the block are read as the bids and block of `BaseFee`,
with one entry per player: the producer's own entry is always the amount minus
one, which is below every base fee, so it can never be included.

This file gives the arena, its operational context, what any two rounds can
reach under an arbitrary profile, and the outcome and payoffs of honest play. -/
noncomputable section
namespace Dovetail.Mechanisms.TransactionFee
open scoped BigOperators

/-- The parameters of the arena: who produces the block, its capacity, the base
fee, the producer's cost per transaction, and the largest amount. -/
structure Market (m : ℕ) where
  producer : Fin m
  capacity : ℕ
  base : ℕ
  cost : ℕ
  limit : ℕ

variable {m : ℕ}

/-- The setting of `BaseFee` with these parameters. -/
def Market.setting (M : Market m) : Setting :=
  ⟨M.capacity, (M.base : ℚ), (M.cost : ℚ), Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- The bids once placed: an amount up to the limit for each player, or none. -/
abbrev Recorded (M : Market m) := Fin m → Option (Fin (M.limit + 1))

/-- What the producer submits: the players whose transactions it includes and
the number of transactions of its own. -/
abbrev Built (M : Market m) := Finset (Fin m) × Fin (M.capacity + 1)

/-- The state: the bids once placed, and the block once submitted. -/
abbrev Table (M : Market m) := Option (Recorded M) × Option (Built M)

/-- A move: a bid, a block, or nothing. -/
inductive Move (M : Market m) where
  | bid (amount : Fin (M.limit + 1))
  | build (block : Built M)
  | pass

/-- The bid a move places, if any. -/
def Move.bidOf {M : Market m} : Move M → Option (Fin (M.limit + 1))
  | .bid amount => some amount
  | .build _ => none
  | .pass => none

/-- The block a move submits; anything else submits the empty block. -/
def Move.blockOf {M : Market m} : Move M → Built M
  | .build block => block
  | .bid _ => (∅, ⟨0, Nat.succ_pos _⟩)
  | .pass => (∅, ⟨0, Nat.succ_pos _⟩)

/-- The bids placed by a round of moves. -/
def record (M : Market m) (actions : Fin m → Move M) : Recorded M :=
  fun i => (actions i).bidOf

/-- The block submitted by the producer in a round of moves. -/
def submitted (M : Market m) (actions : Fin m → Move M) : Built M :=
  (actions M.producer).blockOf

/-- One round: bids are recorded first, then the producer's block; after that
nothing changes. -/
def proceed (M : Market m) : Table M → (Fin m → Move M) → Table M
  | (none, _), actions => (some (record M actions), none)
  | (some recorded, none), actions => (some recorded, some (submitted M actions))
  | (some recorded, some built), _ => (some recorded, some built)

abbrev arena (M : Market m) : Arena m where
  State := Table M
  Event := Unit
  Action := fun _ => Move M
  EnvAction := Unit
  PrivateType := fun _ => Fin (M.limit + 1)
  View := fun _ => Option (Recorded M)
  EnvView := Unit
  initial _ := PMF.pure (none, none)
  step table _ actions := PMF.pure (proceed M table actions, [])
  observe _ h := (History.current h).1
  envObserve _ := ()

def environment (M : Market m) : (arena M).Environment := fun _ => PMF.pure ()

/-- A recorded bid as an amount. No bid counts as minus one, below every base fee. -/
def amount (M : Market m) : Option (Fin (M.limit + 1)) → ℚ
  | some x => ((x : ℕ) : ℚ)
  | none => -1

/-- The recorded bids as the bids of `BaseFee`. The producer's own entry is
always minus one. -/
def Market.bids (M : Market m) (recorded : Recorded M) : Fin m → ℚ :=
  fun i => if i = M.producer then -1 else amount M (recorded i)

instance feasibleDecidable (s : Setting) (bids : Fin m → ℚ) (B : Block m) :
    Decidable (B.Feasible s bids) := Classical.dec _

/-- The submitted block as a block of `BaseFee`. A block that is not feasible
for the bids, or that was never submitted, is the empty block. -/
def Market.block (M : Market m) (bids : Fin m → ℚ) : Option (Built M) → Block m
  | some built =>
    if (⟨built.1, (built.2 : ℕ)⟩ : Block m).Feasible M.setting bids
      then ⟨built.1, (built.2 : ℕ)⟩ else ⟨∅, 0⟩
  | none => ⟨∅, 0⟩

/-- The players' values as amounts. -/
def Market.values (M : Market m) (θ : Fin m → Fin (M.limit + 1)) : Fin m → ℚ :=
  fun i => ((θ i : ℕ) : ℚ)

/-- A player's utility from a state: the producer's utility for the producer,
a user's utility for anyone else, and nothing before the bids are placed. -/
def worth (M : Market m) (θ : Fin m → Fin (M.limit + 1)) (table : Table M) (j : Fin m) : ℚ :=
  match table.1 with
  | none => 0
  | some recorded =>
    if j = M.producer then
      producerUtility M.setting (M.bids recorded) (M.block (M.bids recorded) table.2)
    else userUtility (M.values θ) (M.bids recorded) (M.block (M.bids recorded) table.2) j

/-- There are finitely many states, so utilities are bounded. -/
def ceiling (M : Market m) (θ : Fin m → Fin (M.limit + 1)) (j : Fin m) : ℝ :=
  ∑ table : Table M, |(worth M θ table j : ℝ)|

/-- For every market, values, player and state, the absolute value of the player's utility is at
most the arena's ceiling for that player. -/
theorem worth_bounded (M : Market m) (θ : Fin m → Fin (M.limit + 1)) (j : Fin m)
    (table : Table M) : |(worth M θ table j : ℝ)| ≤ ceiling M θ j :=
  Finset.single_le_sum (f := fun table : Table M => |(worth M θ table j : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ table)

def context (M : Market m) : OperationalContext (arena M) where
  prior := PMF.pure (fun _ => ⟨0, Nat.succ_pos _⟩)
  environments := {environment M}
  environments_nonempty := ⟨environment M, rfl⟩
  horizon := 2
  utility := fun θ h j => (worth M θ (History.current h) j : ℝ)
  outside := fun _ _ => 0
  integrable := fun θ σ η _ j =>
    Probability.bounded_summable ((arena M).run θ σ η 2)
      (fun h => (worth M θ (History.current h) j : ℝ)) (ceiling M θ j)
      (fun h => worth_bounded M θ j (History.current h))

/-- The environment of a market is one of the environments of the market's operational context. -/
theorem environment_mem (M : Market m) : environment M ∈ (context M).environments := rfl

/-- One round under any profile: the new state comes from the old one by a
round of moves, each of which its player's strategy can make. -/
theorem step_support (M : Market m) (θ : (arena M).Types) (σ : (arena M).Profile)
    (h h' : (arena M).Hist)
    (reached : h' ∈ ((arena M).next θ σ (environment M) h).support) :
    ∃ actions : Fin m → Move M,
      (∀ j, actions j ∈ (σ j (θ j) (History.current h).1).support) ∧
        History.current h' = proceed M (History.current h) actions := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨a, ha, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  have settled : out ∈ (PMF.pure
      ((proceed M (History.current h) a, ([] : List Unit)))).support := ho
  have landed : out = (proceed M (History.current h) a, []) :=
    (PMF.mem_support_pure_iff _ _).mp settled
  refine ⟨a, ?_, ?_⟩
  · intro j
    exact independent_support _ a ha j
  · rw [landed] <;> rfl

/-- Two rounds under any profile: a round of moves made with no bids in view,
then a round made with the recorded bids in view, give the final state. -/
theorem two_rounds (M : Market m) (θ : (arena M).Types) (σ : (arena M).Profile)
    (h : (arena M).Hist)
    (reached : h ∈ ((arena M).run θ σ (environment M) 2).support) :
    ∃ first second : Fin m → Move M,
      (∀ j, first j ∈ (σ j (θ j) none).support) ∧
      (∀ j, second j ∈ (σ j (θ j) (some (record M first))).support) ∧
      History.current h = (some (record M first), some (submitted M second)) := by
  have outer : h ∈ (((arena M).run θ σ (environment M) 1).bind
      ((arena M).next θ σ (environment M))).support := reached
  obtain ⟨h1, reached1, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
  have inner : h1 ∈ (((arena M).run θ σ (environment M) 0).bind
      ((arena M).next θ σ (environment M))).support := reached1
  obtain ⟨h0, reached0, earlier⟩ := (PMF.mem_support_bind_iff _ _ _).mp inner
  have began : h0 ∈ ((PMF.pure ((none, none) : Table M)).map History.start).support :=
    reached0
  obtain ⟨table, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
  have empty : table = (none, none) := (PMF.mem_support_pure_iff _ _).mp opened
  subst empty
  obtain ⟨first, firstSupport, firstState⟩ := step_support M θ σ _ h1 earlier
  obtain ⟨second, secondSupport, secondState⟩ := step_support M θ σ h1 h later
  have stateOne : History.current h1 = (some (record M first), none) := firstState
  refine ⟨first, second, ?_, ?_, ?_⟩
  · intro j
    exact firstSupport j
  · intro j
    have possible := secondSupport j
    rw [stateOne] at possible
    exact possible
  · rw [secondState, stateOne] <;> rfl

/-- The honest bid as an amount within the limit. -/
def honestAmount (M : Market m) (v : Fin (M.limit + 1)) : Fin (M.limit + 1) :=
  ⟨min (M.base + M.cost) v.val, lt_of_le_of_lt (min_le_right _ _) v.isLt⟩

/-- The honest block for the recorded bids, as a submission. -/
def honestBuilt (M : Market m) (recorded : Recorded M) : Built M :=
  (eligible M.setting (M.bids recorded), ⟨0, Nat.succ_pos _⟩)

/-- The honest move: a user bids when no bids are in view, and the producer
submits the honest block once they are. -/
def honestMove (M : Market m) (j : Fin m) (v : Fin (M.limit + 1)) :
    Option (Recorded M) → Move M
  | none => if j = M.producer then Move.pass else Move.bid (honestAmount M v)
  | some recorded => if j = M.producer then Move.build (honestBuilt M recorded) else Move.pass

def honest (M : Market m) : (arena M).Profile :=
  fun j v view => PMF.pure (honestMove M j v view)

/-- The bids recorded under honest play. -/
def honestRecord (M : Market m) (θ : Fin m → Fin (M.limit + 1)) : Recorded M :=
  fun i => if i = M.producer then none else some (honestAmount M (θ i))

/-- The final state of honest play. -/
def honestTable (M : Market m) (θ : Fin m → Fin (M.limit + 1)) : Table M :=
  (some (honestRecord M θ), some (honestBuilt M (honestRecord M θ)))

/-- The bids of honest play as amounts. -/
def honestAmounts (M : Market m) (θ : Fin m → Fin (M.limit + 1)) : Fin m → ℚ :=
  M.bids (honestRecord M θ)

/-- The base fee is high enough for these values: the honest block fits. -/
def Fits (M : Market m) (θ : Fin m → Fin (M.limit + 1)) : Prop :=
  (eligible M.setting (honestAmounts M θ)).card ≤ M.capacity

/-- Honest play reaches exactly one final state. -/
theorem honest_reaches (M : Market m) (θ : (arena M).Types) (h : (arena M).Hist)
    (reached : h ∈ ((arena M).run θ (honest M) (environment M) 2).support) :
    History.current h = honestTable M θ := by
  obtain ⟨first, second, firstSupport, secondSupport, final⟩ :=
    two_rounds M θ (honest M) h reached
  have firstMove : ∀ j, first j = honestMove M j (θ j) none := fun j =>
    (PMF.mem_support_pure_iff _ _).mp (firstSupport j)
  have recorded : record M first = honestRecord M θ := by
    funext i
    show (first i).bidOf = honestRecord M θ i
    rw [firstMove i]
    by_cases isProducer : i = M.producer
    · have move : honestMove M i (θ i) none = Move.pass := ite_eq_left isProducer
      have target : honestRecord M θ i = none := ite_eq_left isProducer
      rw [move, target] <;> rfl
    · have move : honestMove M i (θ i) none = Move.bid (honestAmount M (θ i)) :=
        ite_eq_right isProducer
      have target : honestRecord M θ i = some (honestAmount M (θ i)) :=
        ite_eq_right isProducer
      rw [move, target] <;> rfl
  have built : submitted M second = honestBuilt M (record M first) := by
    have move : second M.producer =
        honestMove M M.producer (θ M.producer) (some (record M first)) :=
      (PMF.mem_support_pure_iff _ _).mp (secondSupport M.producer)
    have chosen : honestMove M M.producer (θ M.producer) (some (record M first)) =
        Move.build (honestBuilt M (record M first)) := ite_eq_left rfl
    show (second M.producer).blockOf = honestBuilt M (record M first)
    rw [move, chosen] <;> rfl
  rw [final, built, recorded] <;> rfl

/-- A player's payoff from honest play is its utility in that state. -/
theorem honest_payoff (M : Market m) (θ : (arena M).Types) (j : Fin m) :
    ((context M).game θ (environment M) (environment_mem M)).payoff (honest M) j =
      (worth M θ (honestTable M θ) j : ℝ) := by
  have constant : ∀ h ∈ ((arena M).run θ (honest M) (environment M) 2).support,
      (worth M θ (History.current h) j : ℝ) = (worth M θ (honestTable M θ) j : ℝ) := by
    intro h reached
    rw [honest_reaches M θ h reached]
  exact Probability.expectation_of_constant_support
    ((arena M).run θ (honest M) (environment M) 2)
    (fun h => (worth M θ (History.current h) j : ℝ))
    ((context M).integrable θ (honest M) (environment M) (environment_mem M) j)
    (worth M θ (honestTable M θ) j : ℝ) constant

/-- The honest bid as an amount within the limit is the honest bid for the same value: the base
fee plus the producer's cost, capped by the value. -/
theorem honest_amount_eq (M : Market m) (v : Fin (M.limit + 1)) :
    (((honestAmount M v : Fin (M.limit + 1)) : ℕ) : ℚ) =
      honestBid M.setting ((v : ℕ) : ℚ) := by
  show ((min (M.base + M.cost) (v : ℕ) : ℕ) : ℚ) =
    min ((M.base : ℚ) + (M.cost : ℚ)) ((v : ℕ) : ℚ)
  rw [Nat.cast_min, Nat.cast_add]

/-- Under honest play a user's recorded bid is the honest bid for its value. -/
theorem honestAmounts_user (M : Market m) (θ : Fin m → Fin (M.limit + 1)) (j : Fin m)
    (user : j ≠ M.producer) :
    honestAmounts M θ j = honestBid M.setting (M.values θ j) := by
  have outer : honestAmounts M θ j = amount M (honestRecord M θ j) := ite_eq_right user
  have inner : honestRecord M θ j = some (honestAmount M (θ j)) := ite_eq_right user
  rw [outer, inner]
  exact honest_amount_eq M (θ j)

/-- In the bids of honest play the producer's own entry is minus one, below every bid that could
be included. -/
theorem honestAmounts_producer (M : Market m) (θ : Fin m → Fin (M.limit + 1)) :
    honestAmounts M θ M.producer = -1 := ite_eq_left rfl

/-- If the honest block fits, it is the block that stands at the end of honest play. -/
theorem honest_block (M : Market m) (θ : Fin m → Fin (M.limit + 1)) (fits : Fits M θ) :
    M.block (honestAmounts M θ) (some (honestBuilt M (honestRecord M θ))) =
      honestBlock M.setting (honestAmounts M θ) :=
  ite_eq_left (honestBlock_feasible M.setting (honestAmounts M θ) fits)

/-- A user's utility at the end of honest play is its surplus. -/
theorem honest_worth_user (M : Market m) (θ : Fin m → Fin (M.limit + 1)) (j : Fin m)
    (user : j ≠ M.producer) (fits : Fits M θ) :
    worth M θ (honestTable M θ) j = surplus M.setting (M.values θ j) := by
  have unfolded : worth M θ (honestTable M θ) j =
      userUtility (M.values θ) (honestAmounts M θ)
        (M.block (honestAmounts M θ) (some (honestBuilt M (honestRecord M θ)))) j :=
    ite_eq_right user
  rw [unfolded, honest_block M θ fits]
  exact honest_own_utility M.setting (M.values θ) (honestAmounts M θ) j
    (honestAmounts_user M θ j user)

/-- The producer's utility at the end of honest play is what the honest block
earns on the honest bids. -/
theorem honest_worth_producer (M : Market m) (θ : Fin m → Fin (M.limit + 1))
    (fits : Fits M θ) :
    worth M θ (honestTable M θ) M.producer =
      producerUtility M.setting (honestAmounts M θ)
        (honestBlock M.setting (honestAmounts M θ)) := by
  have unfolded : worth M θ (honestTable M θ) M.producer =
      producerUtility M.setting (honestAmounts M θ)
        (M.block (honestAmounts M θ) (some (honestBuilt M (honestRecord M θ)))) :=
    ite_eq_left rfl
  rw [unfolded, honest_block M θ fits]

/-- What the honest block earns on the honest bids is nothing: tips equal the
producer's cost, and its own entry is never included. -/
theorem honest_earnings (M : Market m) (θ : Fin m → Fin (M.limit + 1)) :
    producerUtility M.setting (honestAmounts M θ)
      (honestBlock M.setting (honestAmounts M θ)) = 0 := by
  have each : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (if i ∈ (honestBlock M.setting (honestAmounts M θ)).included
        then honestAmounts M θ i - M.setting.base - M.setting.cost else 0) = 0 := by
    intro i _
    by_cases isProducer : i = M.producer
    · by_cases member : i ∈ (honestBlock M.setting (honestAmounts M θ)).included
      · exfalso
        have worthIt := (mem_eligible (s := M.setting) (bids := honestAmounts M θ)
          (i := i)).mp member
        rw [isProducer, honestAmounts_producer] at worthIt
        linarith [M.setting.base_nonneg, M.setting.cost_nonneg]
      · exact ite_eq_right member
    · exact honest_own_margin M.setting (honestAmounts M θ) i (M.values θ i)
        (honestAmounts_user M θ i isProducer)
  have total := Finset.sum_eq_zero each
  show ∑ i, (if i ∈ (honestBlock M.setting (honestAmounts M θ)).included
      then honestAmounts M θ i - M.setting.base - M.setting.cost else 0) -
    ((0 : ℕ) : ℚ) * (M.setting.base + M.setting.cost) = 0
  rw [total]
  norm_num

/-- If the honest block fits, a user's payoff from honest play is its surplus. -/
theorem honest_user_payoff (M : Market m) (θ : (arena M).Types) (j : Fin m)
    (user : j ≠ M.producer) (fits : Fits M θ) :
    ((context M).game θ (environment M) (environment_mem M)).payoff (honest M) j =
      (surplus M.setting (M.values θ j) : ℝ) := by
  rw [honest_payoff M θ j, honest_worth_user M θ j user fits]

/-- If the honest block fits, the producer's payoff from honest play is zero. -/
theorem honest_producer_payoff (M : Market m) (θ : (arena M).Types) (fits : Fits M θ) :
    ((context M).game θ (environment M) (environment_mem M)).payoff (honest M) M.producer =
      0 := by
  rw [honest_payoff M θ M.producer, honest_worth_producer M θ fits, honest_earnings M θ]
  norm_num

end Dovetail.Mechanisms.TransactionFee
