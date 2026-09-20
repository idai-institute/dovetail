import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.AtomicRPC
open FiniteSystems

def machine : ExplicitMachine RPCState :=
  ⟨⟨[0, 0], [0, 0], -1⟩, rpcNext true⟩

def certificateStates : List RPCState := [
  ⟨[0, 0], [0, 0], -1⟩,
  ⟨[1, 0], [1, 0], -1⟩,
  ⟨[0, 1], [0, 1], -1⟩,
  ⟨[1, 1], [1, 1], -1⟩]

/-- Kernel-checked against the Lean transition function and state predicate. -/
theorem certificate : machine.check certificateStates rpcSafe = true := by decide

theorem all_executions {ρ : Trace RPCState}
    (hρ : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    Temporal.Always (fun s => rpcSafe s = true) ρ :=
  machine.safety_of_check certificate hρ

theorem all_arena_strategies (θ : machine.arena.Types)
    (σ : machine.arena.Profile) (η : machine.arena.Environment) (time : ℕ) :
    ∀ h ∈ (machine.arena.run θ σ η time).support,
      rpcSafe (History.current h) = true :=
  machine.arena_safe certificate θ σ η time

end Dovetail.Examples.AtomicRPC

