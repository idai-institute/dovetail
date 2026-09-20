import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.TEEDurable
open FiniteSystems

def machine : ExplicitMachine WalletState :=
  ⟨⟨1, 0, 0, 0⟩, walletNext true⟩

def certificateStates : List WalletState := [
  ⟨1, 0, 0, 0⟩,
  ⟨0, 1, 1, 1⟩,
  ⟨1, 0, 1, 1⟩]

/-- Kernel-checked against the Lean transition function and state predicate. -/
theorem certificate : machine.check certificateStates walletSafe = true := by decide

theorem all_executions {ρ : Trace WalletState}
    (hρ : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    Temporal.Always (fun s => walletSafe s = true) ρ :=
  machine.safety_of_check certificate hρ

theorem all_arena_strategies (θ : machine.arena.Types)
    (σ : machine.arena.Profile) (η : machine.arena.Environment) (time : ℕ) :
    ∀ h ∈ (machine.arena.run θ σ η time).support,
      walletSafe (History.current h) = true :=
  machine.arena_safe certificate θ σ η time

end Dovetail.Examples.TEEDurable

