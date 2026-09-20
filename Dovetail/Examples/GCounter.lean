import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.GCounter
open FiniteSystems

def machine : ExplicitMachine GCounterState :=
  ⟨⟨[[0, 0], [0, 0]], [0, 0]⟩, gCounterNext⟩

def certificateStates : List GCounterState := [
  ⟨[[0, 0], [0, 0]], [0, 0]⟩,
  ⟨[[1, 0], [0, 0]], [1, 0]⟩,
  ⟨[[0, 0], [0, 1]], [0, 1]⟩,
  ⟨[[1, 0], [1, 0]], [1, 0]⟩,
  ⟨[[1, 0], [0, 1]], [1, 1]⟩,
  ⟨[[0, 1], [0, 1]], [0, 1]⟩,
  ⟨[[1, 0], [1, 1]], [1, 1]⟩,
  ⟨[[1, 1], [0, 1]], [1, 1]⟩,
  ⟨[[1, 1], [1, 1]], [1, 1]⟩]

/-- Kernel-checked against the Lean transition function and state predicate. -/
theorem certificate : machine.check certificateStates gCounterSafe = true := by decide

theorem all_executions {ρ : Trace GCounterState}
    (hρ : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    Temporal.Always (fun s => gCounterSafe s = true) ρ :=
  machine.safety_of_check certificate hρ

theorem all_arena_strategies (θ : machine.arena.Types)
    (σ : machine.arena.Profile) (η : machine.arena.Environment) (time : ℕ) :
    ∀ h ∈ (machine.arena.run θ σ η time).support,
      gCounterSafe (History.current h) = true :=
  machine.arena_safe certificate θ σ η time

end Dovetail.Examples.GCounter

