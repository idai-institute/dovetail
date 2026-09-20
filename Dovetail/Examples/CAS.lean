import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.CAS
open FiniteSystems

def machine : ExplicitMachine CounterState :=
  ⟨⟨0, [0, 0], [-1, -1], [-1, -1]⟩, counterNext true⟩

def certificateStates : List CounterState := [
  ⟨0, [0, 0], [-1, -1], [-1, -1]⟩,
  ⟨0, [1, 0], [0, -1], [-1, -1]⟩,
  ⟨0, [0, 1], [-1, 0], [-1, -1]⟩,
  ⟨1, [2, 0], [0, -1], [0, -1]⟩,
  ⟨0, [1, 1], [0, 0], [-1, -1]⟩,
  ⟨1, [0, 2], [-1, 0], [-1, 0]⟩,
  ⟨1, [2, 1], [0, 1], [0, -1]⟩,
  ⟨1, [2, 1], [0, 0], [0, -1]⟩,
  ⟨1, [1, 2], [0, 0], [-1, 0]⟩,
  ⟨1, [1, 2], [1, 0], [-1, 0]⟩,
  ⟨2, [2, 2], [0, 1], [0, 1]⟩,
  ⟨1, [2, 0], [0, 0], [0, -1]⟩,
  ⟨1, [0, 2], [0, 0], [-1, 0]⟩,
  ⟨2, [2, 2], [1, 0], [1, 0]⟩]

/-- Kernel-checked against the Lean transition function and state predicate. -/
theorem certificate : machine.check certificateStates counterSafe = true := by decide

theorem all_executions {ρ : Trace CounterState}
    (hρ : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    Temporal.Always (fun s => counterSafe s = true) ρ :=
  machine.safety_of_check certificate hρ

theorem all_arena_strategies (θ : machine.arena.Types)
    (σ : machine.arena.Profile) (η : machine.arena.Environment) (time : ℕ) :
    ∀ h ∈ (machine.arena.run θ σ η time).support,
      counterSafe (History.current h) = true :=
  machine.arena_safe certificate θ σ η time

end Dovetail.Examples.CAS

