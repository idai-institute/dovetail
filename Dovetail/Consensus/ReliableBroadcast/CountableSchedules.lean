import Dovetail.Consensus.ReliableBroadcast.Liveness
import Dovetail.Protocol.Async.CountableScheduler
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.GetD

namespace Dovetail.Consensus.ReliableBroadcast
namespace CountableSchedules
variable {n : ℕ} {Value : Type} [DecidableEq Value]

def valueTasks (C : Config n Value) (v : Value) : List (Action n Value) :=
  [.start] ++ ((List.finRange n).flatMap fun i =>
    [.echo i v, .ready i v, .deliver i v] ++
    ((List.finRange n).flatMap fun j =>
      [.receive i (message C j .init v), .receive i (message C j .echo v), .receive i (message C j .ready v)]))

theorem tasks_complete (C : Config n Value) (s : State n Value) (a : Action n Value)
    (enabled : Enabled C s a) : ∃ v, a ∈ valueTasks C v := by
  have receives : ∀ i j p v, Action.receive i (message C j p v) ∈ valueTasks C v := by
    intro i j p v
    simp only [valueTasks, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_finRange, true_and]
    right
    refine ⟨i, Or.inr ⟨j, ?_⟩⟩
    cases p <;> simp
  cases a with
  | start => exact ⟨C.input, by simp [valueTasks]⟩
  | inject _ | idle => exact enabled.elim
  | receive i m =>
    have session := enabled.2.2.1.1
    obtain ⟨sessionId, sender, phase, value⟩ := m
    dsimp at session
    subst sessionId
    exact ⟨value, receives i sender phase value⟩
  | echo i v => exact ⟨v, by simp [valueTasks]⟩
  | ready i v => exact ⟨v, by simp [valueTasks]⟩
  | deliver i v => exact ⟨v, by simp [valueTasks]⟩

variable [Encodable Value]

def enumerate (C : Config n Value) (index : ℕ) : Action n Value :=
  (valueTasks C ((Encodable.decode (Nat.unpair index).1).getD C.input)).getD (Nat.unpair index).2 .idle

theorem enumerate_complete (C : Config n Value) (s : State n Value) (a : Action n Value)
    (enabled : Enabled C s a) : ∃ index, enumerate C index = a := by
  obtain ⟨v, member⟩ := tasks_complete C s a enabled
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp member
  refine ⟨Nat.pair (Encodable.encode v) k, ?_⟩
  simpa [enumerate, Nat.unpair_pair, Encodable.encodek, List.getElem?_eq_getElem hk] using eq

def fairRun (C : Config n Value) : Run C :=
  Protocol.Async.Execution.ofSchedule initial (step C) (Protocol.Async.dovetail (enumerate C))

theorem fairRun_fair (C : Config n Value) : Fair (fairRun C) :=
  Protocol.Async.dovetail_fair initial (step C) (enumerate C) (Enabled C) (enumerate_complete C)

/-- Includes unbounded natural numbers and arbitrary finite byte strings. No
finite payload bound, finite-state exploration or assumed termination is used. -/
theorem actual_honest_termination (C : Config n Value) (resilient : Resilient C)
    (source : C.sender ∉ C.faults) (valid : C.valid C.input = true) :
    ∃ t, ∀ i ∈ honest C, ((fairRun C).state t).delivered i = some C.input :=
  validity C resilient (fairRun C) (fairRun_fair C) source valid
end CountableSchedules
end Dovetail.Consensus.ReliableBroadcast
