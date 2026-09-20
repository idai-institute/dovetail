import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.TwoPCTimeout
open FiniteSystems

def machine : ExplicitMachine CommitState :=
  ⟨⟨[0, 0], "", false⟩, commitNext true⟩

def certificateStates : List CommitState := [
  ⟨[0, 0], "", false⟩,
  ⟨[0, 0], "", true⟩,
  ⟨[1, 0], "", false⟩,
  ⟨[0, 1], "", false⟩,
  ⟨[0, 0], "A", false⟩,
  ⟨[1, 0], "", true⟩,
  ⟨[1, 1], "", false⟩,
  ⟨[1, 0], "A", false⟩,
  ⟨[3, 0], "", false⟩,
  ⟨[0, 1], "", true⟩,
  ⟨[0, 1], "A", false⟩,
  ⟨[0, 3], "", false⟩,
  ⟨[0, 0], "A", true⟩,
  ⟨[3, 0], "A", false⟩,
  ⟨[0, 3], "A", false⟩,
  ⟨[3, 0], "", true⟩,
  ⟨[1, 1], "", true⟩,
  ⟨[1, 1], "A", false⟩,
  ⟨[1, 1], "C", false⟩,
  ⟨[3, 1], "", false⟩,
  ⟨[1, 3], "", false⟩,
  ⟨[1, 0], "A", true⟩,
  ⟨[1, 3], "A", false⟩,
  ⟨[0, 3], "", true⟩,
  ⟨[0, 1], "A", true⟩,
  ⟨[3, 1], "A", false⟩,
  ⟨[3, 0], "A", true⟩,
  ⟨[3, 3], "A", false⟩,
  ⟨[0, 3], "A", true⟩,
  ⟨[3, 1], "", true⟩,
  ⟨[1, 3], "", true⟩,
  ⟨[1, 1], "A", true⟩,
  ⟨[1, 1], "C", true⟩,
  ⟨[2, 1], "C", false⟩,
  ⟨[1, 2], "C", false⟩,
  ⟨[3, 1], "C", false⟩,
  ⟨[1, 3], "C", false⟩,
  ⟨[3, 3], "", false⟩,
  ⟨[1, 3], "A", true⟩,
  ⟨[3, 1], "A", true⟩,
  ⟨[3, 3], "A", true⟩,
  ⟨[3, 3], "", true⟩,
  ⟨[3, 1], "C", true⟩,
  ⟨[1, 3], "C", true⟩,
  ⟨[2, 1], "C", true⟩,
  ⟨[2, 2], "C", false⟩,
  ⟨[2, 3], "C", false⟩,
  ⟨[1, 2], "C", true⟩,
  ⟨[3, 2], "C", false⟩,
  ⟨[3, 3], "C", false⟩,
  ⟨[3, 3], "C", true⟩,
  ⟨[2, 3], "C", true⟩,
  ⟨[2, 2], "C", true⟩,
  ⟨[3, 2], "C", true⟩]

def counterexample : List CommitState := [
  ⟨[0, 0], "", false⟩,
  ⟨[1, 0], "", false⟩,
  ⟨[1, 1], "", false⟩,
  ⟨[1, 1], "C", false⟩,
  ⟨[2, 1], "C", false⟩,
  ⟨[2, 3], "C", false⟩]

/-- A concrete bad prefix checked against the actual Lean transitions. -/
theorem counterexample_valid : machine.BadPrefix commitSafe counterexample := by decide

end Dovetail.Examples.TwoPCTimeout

