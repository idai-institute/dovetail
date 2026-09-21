import Dovetail.Consensus.ReliableBroadcast.Liveness
import Dovetail.Protocol.Async.Scheduler

/-! Non-vacuity: a fair execution exists for every finite payload alphabet,
committee, and fault configuration. Faulty nodes send nothing in this witness.
The safety/liveness theorems themselves do not require a finite alphabet. -/
namespace Dovetail.Consensus.ReliableBroadcast
variable {n : ℕ} {Value : Type} [DecidableEq Value] [Fintype Value]

noncomputable def tasks (C : Config n Value) : List (Action n Value) :=
  [.start] ++ (Finset.univ.toList.flatMap fun i : Fin n =>
    Finset.univ.toList.flatMap fun v : Value =>
      [.echo i v, .ready i v, .deliver i v] ++
      (Finset.univ.toList.flatMap fun j : Fin n =>
        [.receive i (message C j .init v), .receive i (message C j .echo v), .receive i (message C j .ready v)]))

omit [DecidableEq Value] in
theorem tasks_nonempty (C : Config n Value) : 0 < (tasks C).length := by simp [tasks]

theorem tasks_complete (C : Config n Value) (s : State n Value) (a : Action n Value)
    (enabled : Enabled C s a) : a ∈ tasks C := by
  have receives : ∀ i j p v, Action.receive i (message C j p v) ∈ tasks C := by
    intro i j p v
    simp only [tasks, List.mem_append, List.mem_singleton, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, true_and]
    right
    refine ⟨i, v, Or.inr ⟨j, ?_⟩⟩
    cases p <;> simp
  cases a with
  | start => simp [tasks]
  | inject _ => exact enabled.elim
  | idle => exact enabled.elim
  | receive i m =>
    have session := enabled.2.2.1.1
    obtain ⟨sessionId, sender, phase, value⟩ := m
    dsimp at session
    subst sessionId
    exact receives i sender phase value
  | echo i v =>
    simp only [tasks, List.mem_append, List.mem_singleton, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, v, Or.inl (by simp)⟩
  | ready i v =>
    simp only [tasks, List.mem_append, List.mem_singleton, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, v, Or.inl (by simp)⟩
  | deliver i v =>
    simp only [tasks, List.mem_append, List.mem_singleton, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, v, Or.inl (by simp)⟩

noncomputable def fairRun (C : Config n Value) : Run C :=
  Protocol.Async.Execution.ofSchedule initial (step C)
    (Protocol.Async.roundRobin (tasks C) (tasks_nonempty C))

theorem fairRun_fair (C : Config n Value) : Fair (fairRun C) :=
  Protocol.Async.roundRobin_fair initial (step C) (tasks C) (tasks_nonempty C) (Enabled C) (tasks_complete C)

theorem fair_execution_exists (C : Config n Value) : ∃ run : Run C, Fair run := ⟨fairRun C, fairRun_fair C⟩

theorem actual_honest_termination (C : Config n Value) (resilient : Resilient C)
    (sender_honest : C.sender ∉ C.faults) (valid : C.valid C.input = true) :
    ∃ t, ∀ i ∈ honest C, ((fairRun C).state t).delivered i = some C.input :=
  validity C resilient (fairRun C) (fairRun_fair C) sender_honest valid
end Dovetail.Consensus.ReliableBroadcast
