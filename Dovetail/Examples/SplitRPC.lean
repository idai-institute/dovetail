import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.SplitRPC
open FiniteSystems

def machine : ExplicitMachine RPCState :=
  ⟨⟨[0, 0], [0, 0], -1⟩, rpcNext false⟩

def certificateStates : List RPCState := [
  ⟨[0, 0], [0, 0], -1⟩,
  ⟨[0, 0], [1, 0], 0⟩,
  ⟨[0, 0], [0, 1], 1⟩,
  ⟨[0, 0], [1, 0], -1⟩,
  ⟨[1, 0], [1, 0], -1⟩,
  ⟨[0, 0], [0, 1], -1⟩,
  ⟨[0, 1], [0, 1], -1⟩,
  ⟨[0, 0], [2, 0], 0⟩,
  ⟨[0, 0], [1, 1], 1⟩,
  ⟨[1, 0], [1, 1], 1⟩,
  ⟨[0, 0], [1, 1], 0⟩,
  ⟨[0, 0], [0, 2], 1⟩,
  ⟨[0, 1], [1, 1], 0⟩,
  ⟨[0, 0], [1, 1], -1⟩,
  ⟨[0, 1], [1, 1], -1⟩,
  ⟨[1, 0], [1, 1], -1⟩,
  ⟨[1, 1], [1, 1], -1⟩,
  ⟨[0, 0], [2, 1], 0⟩,
  ⟨[0, 0], [1, 2], 1⟩,
  ⟨[0, 1], [2, 1], 0⟩,
  ⟨[1, 0], [1, 2], 1⟩]

def counterexample : List RPCState := [
  ⟨[0, 0], [0, 0], -1⟩,
  ⟨[0, 0], [1, 0], 0⟩,
  ⟨[0, 0], [1, 0], -1⟩,
  ⟨[0, 0], [2, 0], 0⟩]

/-- A concrete bad prefix checked against the actual Lean transitions. -/
theorem counterexample_valid : machine.BadPrefix rpcSafe counterexample := by decide

end Dovetail.Examples.SplitRPC

