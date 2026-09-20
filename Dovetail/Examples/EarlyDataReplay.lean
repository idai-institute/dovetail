import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.EarlyDataReplay
open FiniteSystems

def machine : ExplicitMachine EarlyState :=
  ⟨⟨[0, 0], 0⟩, earlyNext false⟩

def certificateStates : List EarlyState := [
  ⟨[0, 0], 0⟩,
  ⟨[1, 0], 1⟩,
  ⟨[0, 1], 1⟩,
  ⟨[1, 1], 2⟩]

def counterexample : List EarlyState := [
  ⟨[0, 0], 0⟩,
  ⟨[1, 0], 1⟩,
  ⟨[1, 1], 2⟩]

/-- A concrete bad prefix checked against the actual Lean transitions. -/
theorem counterexample_valid : machine.BadPrefix earlySafe counterexample := by decide

end Dovetail.Examples.EarlyDataReplay

