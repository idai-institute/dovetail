import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.TwoPC
open FiniteSystems

def machine : ExplicitMachine CommitState :=
  ⟨⟨[0, 0], "", false⟩, commitNext false⟩

def certificateStates : List CommitState := [
  ⟨[0, 0], "", false⟩,
  ⟨[0, 0], "", true⟩,
  ⟨[1, 0], "", false⟩,
  ⟨[0, 1], "", false⟩,
  ⟨[0, 0], "A", false⟩,
  ⟨[1, 0], "", true⟩,
  ⟨[1, 1], "", false⟩,
  ⟨[1, 0], "A", false⟩,
  ⟨[0, 1], "", true⟩,
  ⟨[0, 1], "A", false⟩,
  ⟨[0, 0], "A", true⟩,
  ⟨[3, 0], "A", false⟩,
  ⟨[0, 3], "A", false⟩,
  ⟨[1, 1], "", true⟩,
  ⟨[1, 1], "A", false⟩,
  ⟨[1, 1], "C", false⟩,
  ⟨[1, 0], "A", true⟩,
  ⟨[1, 3], "A", false⟩,
  ⟨[0, 1], "A", true⟩,
  ⟨[3, 1], "A", false⟩,
  ⟨[3, 0], "A", true⟩,
  ⟨[3, 3], "A", false⟩,
  ⟨[0, 3], "A", true⟩,
  ⟨[1, 1], "A", true⟩,
  ⟨[1, 1], "C", true⟩,
  ⟨[2, 1], "C", false⟩,
  ⟨[1, 2], "C", false⟩,
  ⟨[1, 3], "A", true⟩,
  ⟨[3, 1], "A", true⟩,
  ⟨[3, 3], "A", true⟩,
  ⟨[2, 1], "C", true⟩,
  ⟨[2, 2], "C", false⟩,
  ⟨[1, 2], "C", true⟩,
  ⟨[2, 2], "C", true⟩]

/-- Kernel-checked against the Lean transition function and state predicate. -/
theorem certificate : machine.check certificateStates commitSafe = true := by decide

theorem all_executions {ρ : Trace CommitState}
    (hρ : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    Temporal.Always (fun s => commitSafe s = true) ρ :=
  machine.safety_of_check certificate hρ

theorem all_arena_strategies (θ : machine.arena.Types)
    (σ : machine.arena.Profile) (η : machine.arena.Environment) (time : ℕ) :
    ∀ h ∈ (machine.arena.run θ σ η time).support,
      commitSafe (History.current h) = true :=
  machine.arena_safe certificate θ σ η time

end Dovetail.Examples.TwoPC

