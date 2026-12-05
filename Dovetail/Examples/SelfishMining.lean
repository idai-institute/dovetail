import Dovetail.Consensus.Bitcoin.SelfishMining
import Dovetail.Core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! An arena for selfish mining over three block discoveries.

One strategic player, a mining pool, faces miners who follow the protocol. The
discoveries and the tie-breaking draw are a tape drawn at the start, with the law
of `Consensus.Bitcoin.SelfishMining`; the pool never observes the tape, only the
round and whether it holds a withheld block or is in a tie. Before each discovery
the pool decides whether to withhold the block if it is the one to find it.

The transition keeps at most one block withheld: a pool that finds a second
block publishes both, a pool whose withheld block is matched by an honest block
publishes it and the two branches tie, and a tie is settled by the next
discovery. A block still withheld, or a tie still open, when the three
discoveries are over counts for nobody.

This file gives the execution law for any deterministic policy and the final
block counts of two policies: publishing at once, and withholding only a block
found in the first round. -/
noncomputable section
namespace Dovetail.Examples.SelfishMining
open Consensus.Bitcoin.SelfishMining

/-- The pool's share of the hash power and the tie-breaking fraction. -/
structure Setting where
  share : ℝ
  tie : ℝ
  share_nonneg : 0 ≤ share
  share_le_one : share ≤ 1
  tie_nonneg : 0 ≤ tie
  tie_le_one : tie ≤ 1

/-- The law of the tape. -/
def Setting.tapeLaw (s : Setting) : PMF Draws :=
  law s.share_nonneg s.share_le_one s.tie_nonneg s.tie_le_one

/-- The table: the tape, the round, whether the pool holds a withheld block,
whether two branches of equal length compete, and the blocks of the pool and of
the honest miners on the main chain. -/
structure Table where
  tape : Draws
  round : Fin 4
  hidden : Bool
  racing : Bool
  pool : Fin 4
  honest : Fin 4

/-- What the pool observes: the round, and whether it is withholding or in a tie. -/
abbrev Sight := Fin 4 × Bool × Bool

def peek (t : Table) : Sight := (t.round, t.hidden, t.racing)

def deal (tape : Draws) : Table := ⟨tape, 0, false, false, 0, 0⟩

/-- Whether the pool makes the discovery of the current round. -/
def discovery (t : Table) : Bool := ![t.tape.1, t.tape.2.1, t.tape.2.2.1, false] t.round

/-- One discovery. `withhold` is the pool's decision for a block it finds while
holding nothing back. -/
def settle (t : Table) (withhold : Bool) : Table :=
  if t.round = 3 then t
  else if t.racing then
    (if discovery t then { t with round := t.round + 1, racing := false, pool := t.pool + 2 }
     else if t.tape.2.2.2 then
       { t with round := t.round + 1, racing := false, pool := t.pool + 1,
                honest := t.honest + 1 }
     else { t with round := t.round + 1, racing := false, honest := t.honest + 2 })
  else if t.hidden then
    (if discovery t then { t with round := t.round + 1, hidden := false, pool := t.pool + 2 }
     else { t with round := t.round + 1, hidden := false, racing := true })
  else if discovery t then
    (if withhold then { t with round := t.round + 1, hidden := true }
     else { t with round := t.round + 1, pool := t.pool + 1 })
  else { t with round := t.round + 1, honest := t.honest + 1 }

/-- One round under a deterministic policy. -/
def move (choose : Sight → Bool) (t : Table) : Table := settle t (choose (peek t))

/-- The table after the three discoveries. -/
def play (choose : Sight → Bool) (tape : Draws) : Table :=
  move choose (move choose (move choose (deal tape)))

/-- Honest mining: never withhold. -/
def publish : Sight → Bool := fun _ => false

/-- Withhold a block found in the first round; mine honestly afterwards. -/
def withholdFirst : Sight → Bool := fun sight => decide (sight.1 = 0)

def count (b : Bool) : ℕ := bif b then 1 else 0

def publishPool : Draws → ℕ
  | (first, second, third, _) => count first + count second + count third

def publishHonest : Draws → ℕ
  | (first, second, third, _) => count (!first) + count (!second) + count (!third)

def withholdPool : Draws → ℕ
  | (first, second, third, tie) =>
    bif first then
      (bif second then (bif third then 3 else 2) else (bif third then 2 else bif tie then 1 else 0))
    else count second + count third

def withholdHonest : Draws → ℕ
  | (first, second, third, tie) =>
    bif first then
      (bif second then (bif third then 0 else 1) else (bif third then 0 else bif tie then 1 else 2))
    else 1 + count (!second) + count (!third)

/-- Final block counts of honest mining, for every tape. -/
theorem publish_play : ∀ tape : Draws,
    ((play publish tape).pool.val, (play publish tape).honest.val) =
      (publishPool tape, publishHonest tape) := by
  decide +kernel

/-- Final block counts of withholding the first block, for every tape. -/
theorem withhold_play : ∀ tape : Draws,
    ((play withholdFirst tape).pool.val, (play withholdFirst tape).honest.val) =
      (withholdPool tape, withholdHonest tape) := by
  decide +kernel

/-- Excess over a proportional share, from block counts. -/
def tally (α : ℝ) (pool honest : ℕ) : ℝ := (pool : ℝ) - α * ((pool : ℝ) + (honest : ℝ))

/-- Honest mining has expected excess zero over the three discoveries. -/
theorem publish_tally_sum (α γ : ℝ) :
    ∑ x, weight α γ x * tally α (publishPool x) (publishHonest x) = 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, chance, tally, publishPool,
    publishHonest, count, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  push_cast
  ring

/-- Withholding the first block has expected excess equal to the cycle gain:
the honest rounds that follow the cycle add nothing in expectation. -/
theorem withhold_tally_sum (α γ : ℝ) :
    ∑ x, weight α γ x * tally α (withholdPool x) (withholdHonest x) = gain α γ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, chance, tally, withholdPool,
    withholdHonest, count, gain, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  push_cast
  ring

/-- The arena. The tape is in the state and outside every view. -/
abbrev arena (s : Setting) : Arena 1 where
  State := Table
  Event := Unit
  Action := fun _ => Bool
  EnvAction := Unit
  PrivateType := fun _ => Unit
  View := fun _ => Sight
  EnvView := Unit
  initial _ := s.tapeLaw.map deal
  step table _ actions := PMF.pure (settle table (actions 0), [])
  observe _ h := peek (History.current h)
  envObserve _ := ()

/-- The pool following a deterministic policy. -/
def policy (s : Setting) (choose : Sight → Bool) : (arena s).Profile :=
  fun _ _ sight => PMF.pure (choose sight)

def environment (s : Setting) : (arena s).Environment := fun _ => PMF.pure ()

/-- The pool's decision after history `h`. -/
def said (s : Setting) (choose : Sight → Bool) (h : (arena s).Hist) : Joint (arena s).Action :=
  fun _ => choose (peek (History.current h))

/-- The history after one more round. -/
def after (s : Setting) (choose : Sight → Bool) (h : (arena s).Hist) : (arena s).Hist :=
  History.advance h () (said s choose h)
    (settle (History.current h) (said s choose h 0), [])

/-- When the pool follows a deterministic policy, the arena's next state from any history is
certain: the history advanced by one round under that policy. -/
theorem next_policy (s : Setting) (choose : Sight → Bool) (θ : (arena s).Types)
    (h : (arena s).Hist) :
    (arena s).next θ (policy s choose) (environment s) h = PMF.pure (after s choose h) := by
  have together : independent (fun i : Fin 1 => PMF.pure (said s choose h i)) =
      PMF.pure (said s choose h) := independent_pure (said s choose h)
  show ((PMF.pure ()).bind fun e =>
      (independent (fun i : Fin 1 => PMF.pure (said s choose h i))).bind fun actions =>
        (PMF.pure ((settle (History.current h) (actions 0), ([] : List Unit)))).map
          (History.advance h e actions)) =
    PMF.pure (History.advance h () (said s choose h)
      (settle (History.current h) (said s choose h 0), []))
  rw [together]
  simp only [PMF.pure_bind, PMF.pure_map]

/-- The executed arena: three rounds of a deterministic policy are a function of the tape. -/
theorem run_policy (s : Setting) (choose : Sight → Bool) (θ : (arena s).Types) :
    (arena s).run θ (policy s choose) (environment s) 3 =
      s.tapeLaw.map (fun tape =>
        after s choose (after s choose (after s choose (History.start (deal tape))))) := by
  have step : (arena s).next θ (policy s choose) (environment s) =
      fun h => PMF.pure (after s choose h) := funext (next_policy s choose θ)
  show ((((s.tapeLaw.map deal).map History.start).bind
      ((arena s).next θ (policy s choose) (environment s))).bind
      ((arena s).next θ (policy s choose) (environment s))).bind
      ((arena s).next θ (policy s choose) (environment s)) = _
  rw [step]
  show ((((s.tapeLaw.map deal).map History.start).map (after s choose)).map
      (after s choose)).map (after s choose) = _
  simp only [PMF.map_comp, Function.comp_def]

/-- The table at the end of the advanced history is the previous table after one round under the
policy. -/
theorem current_after (s : Setting) (choose : Sight → Bool) (h : (arena s).Hist) :
    History.current (after s choose h) = move choose (History.current h) := rfl

/-- The final table of the executed arena is `play`. -/
theorem final_table (s : Setting) (choose : Sight → Bool) (tape : Draws) :
    History.current
      (after s choose (after s choose (after s choose (History.start (deal tape))))) =
      play choose tape := by
  have first : History.current (after s choose (History.start (deal tape))) =
      move choose (deal tape) := current_after s choose (History.start (deal tape))
  have second : History.current (after s choose (after s choose (History.start (deal tape)))) =
      move choose (move choose (deal tape)) :=
    (current_after s choose (after s choose (History.start (deal tape)))).trans
      (congrArg (move choose) first)
  show _ = move choose (move choose (move choose (deal tape)))
  exact (current_after s choose
    (after s choose (after s choose (History.start (deal tape))))).trans
      (congrArg (move choose) second)

end Dovetail.Examples.SelfishMining
