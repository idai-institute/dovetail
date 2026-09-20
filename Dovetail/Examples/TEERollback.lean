import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.TEERollback
open FiniteSystems

def machine : ExplicitMachine WalletState :=
  ⟨⟨1, 0, 0, 0⟩, walletNext false⟩

def certificateStates : List WalletState := [
  ⟨1, 0, 0, 0⟩,
  ⟨0, 1, 0, 1⟩,
  ⟨1, 0, 0, 1⟩,
  ⟨0, 1, 0, 2⟩]

def counterexample : List WalletState := [
  ⟨1, 0, 0, 0⟩,
  ⟨0, 1, 0, 1⟩,
  ⟨1, 0, 0, 1⟩,
  ⟨0, 1, 0, 2⟩]

/-- A concrete bad prefix checked against the actual Lean transitions. -/
theorem counterexample_valid : machine.BadPrefix walletSafe counterexample := by decide

end Dovetail.Examples.TEERollback

