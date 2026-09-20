import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.TLSRecords
open FiniteSystems

def machine : ExplicitMachine RecordState :=
  ⟨⟨0, false, []⟩, recordNext⟩

def certificateStates : List RecordState := [
  ⟨0, false, []⟩,
  ⟨1, false, [0]⟩,
  ⟨0, true, []⟩,
  ⟨1, true, [0]⟩,
  ⟨2, false, [0, 1]⟩,
  ⟨2, true, [0, 1]⟩]

/-- Kernel-checked against the Lean transition function and state predicate. -/
theorem certificate : machine.check certificateStates recordSafe = true := by decide

theorem all_executions {ρ : Trace RecordState}
    (hρ : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    Temporal.Always (fun s => recordSafe s = true) ρ :=
  machine.safety_of_check certificate hρ

theorem all_arena_strategies (θ : machine.arena.Types)
    (σ : machine.arena.Profile) (η : machine.arena.Environment) (time : ℕ) :
    ∀ h ∈ (machine.arena.run θ σ η time).support,
      recordSafe (History.current h) = true :=
  machine.arena_safe certificate θ σ η time

end Dovetail.Examples.TLSRecords

