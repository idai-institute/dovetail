import Dovetail.Ethereum.BallotComposition

/-! Boundary witnesses for the registry and its conditional protocol composition. -/

open Dovetail.Ethereum.Ballot

private def config : Config := ⟨1, fun i => ⟨i.val + 1, by have := i.isLt; omega⟩, 3⟩
private def call (sender root choice : Nat) : Attestation :=
  ⟨Fin.ofNat _ sender, Fin.ofNat _ root, Fin.ofNat _ choice, 0, true⟩

example : config.Valid 31337 := by decide
example : config.Valid 11155111 := by decide
example : (construct config 1).isNone = true := by decide
example : (construct {config with choices := 17} 31337).isNone = true := by decide
example : (construct {config with participants := fun _ => 1} 31337).isNone = true := by decide

example : ¬ (run config {} [call 1 7 2, call 1 7 2, call 2 7 2]).Finalized := by decide
example : ¬ (run config {} [call 4 7 2, call 1 7 2, call 2 7 2]).Finalized := by decide
example : ¬ (run config {} [call 1 7 2, call 2 8 0, call 3 8 0]).Finalized := by decide
example : (run config {} [call 1 7 2, call 2 7 2, call 3 7 2]).Finalized := by decide

example : Dovetail.Consensus.UnanimousBallot.tally 3 [0, 0, 1] = some 0 ∧
    (run config {} [call 1 7 2, call 2 7 2, call 3 7 2]).choice = 2 := by decide

example : ¬ Accepts config {} {call 1 7 2 with value := 1} := by decide
example : ¬ Accepts config {} {call 1 7 2 with writable := false} := by decide
example : ¬ Accepts config {} (call 1 0 2) := by decide
example : ¬ Accepts config {} (call 1 7 3) := by decide

example : events config (run config {} [call 1 7 2, call 2 7 2]) (call 3 7 2) =
    [.attested 3 7 2, .finalized 7 2] := by decide
example : events config (run config {} [call 1 7 2, call 2 7 2, call 3 7 2]) (call 3 7 2) =
    [.attested 3 7 2] := by decide
