import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.LostUpdate
open FiniteSystems

def machine : ExplicitMachine CounterState :=
  ⟨⟨0, [0, 0], [-1, -1], [-1, -1]⟩, counterNext false⟩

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
  ⟨1, [2, 2], [0, 0], [0, 0]⟩,
  ⟨2, [2, 2], [1, 0], [1, 0]⟩]

def counterexample : List CounterState := [
  ⟨0, [0, 0], [-1, -1], [-1, -1]⟩,
  ⟨0, [1, 0], [0, -1], [-1, -1]⟩,
  ⟨0, [1, 1], [0, 0], [-1, -1]⟩,
  ⟨1, [2, 1], [0, 0], [0, -1]⟩,
  ⟨1, [2, 2], [0, 0], [0, 0]⟩]

/-- A concrete bad prefix checked against the actual Lean transitions. -/
theorem counterexample_valid : machine.BadPrefix counterSafe counterexample := by decide

end Dovetail.Examples.LostUpdate

