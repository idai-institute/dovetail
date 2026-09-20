import Dovetail.Examples.CAS
import Dovetail.Online

/-! The two increment calls of the finite CAS example are invoked before scheduling
starts. Successful CAS is the atomic return event. This projection uses logical event
positions: invocations 0/1, returns 2/3 in CAS-success order. -/
namespace Dovetail.Examples.CAS
open FiniteSystems Properties

def operation (s : CounterState) (i : Fin 2) : Operation (Fin 2) (Fin 2) Unit ℕ :=
  ⟨i, i, (), i.val, if getNat s.pc i.val = 2 then
    some ((atInt s.ret i.val).toNat + 2, (atInt s.ret i.val).toNat) else none⟩

def observed (s : CounterState) : ObservedHistory (Fin 2) (Fin 2) Unit ℕ :=
  ⟨s.mem + 1, [operation s 0, operation s 1]⟩

def completed (s : CounterState) (i : Fin 2) : Completed (Fin 2) (Fin 2) Unit ℕ :=
  ⟨i, i, (), (atInt s.ret i.val).toNat, i.val, (atInt s.ret i.val).toNat + 2⟩

def sequential (s : CounterState) : List (Completed (Fin 2) (Fin 2) Unit ℕ) :=
  let done := ([0, 1] : List (Fin 2)).filter (fun i => getNat s.pc i.val = 2)
  (done.mergeSort (fun i j => (atInt s.ret i.val) ≤ (atInt s.ret j.val))).map (completed s)

def legalIncrement (calls : List (Fin 2 × Unit × ℕ)) : Prop :=
  calls.map (fun call => call.2.2) = List.range calls.length

theorem certificate_linearizable (s : CounterState) (reachable : s ∈ certificateStates) :
    Linearizable (observed s).time legalIncrement (observed s).operations := by
  refine ⟨?_, sequential s, sequential s, ?_, List.Perm.refl _, ?_, ?_⟩
  all_goals
    simp only [certificateStates, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at reachable
    rcases reachable with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [observed, operation, sequential, completed, legalIncrement, WellFormed, EventPositions,
      IsCompletion, RespectsRealTime, getNat, atInt, List.mergeSort]
  all_goals decide

/-- Every prefix of every execution of the original CAS machine has a legal
    operation-history explanation, including prefixes with pending calls. -/
theorem all_execution_histories {ρ : Trace CounterState}
    (run : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    ∀ t, Linearizable (observed (ρ t)).time legalIncrement (observed (ρ t)).operations := by
  obtain ⟨initial, closed, _⟩ := machine.check_spec certificate
  have membership : ∀ t, ρ t ∈ certificateStates := Temporal.invariant
    (fun s hs => hs ▸ initial) (fun s t hs ht => by
      rcases ht with rfl | step
      · exact hs
      · exact closed s hs t step) run
  exact fun t => certificate_linearizable _ (membership t)
end Dovetail.Examples.CAS
