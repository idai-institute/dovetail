import DovetailEthereum.Ballot.Words

/-! Kernel-enumerated identities for the registry's four-byte result word.
Only the uint8 choice and three Boolean flags are enumerated; roots, callers,
addresses, storage maps and executions remain symbolic in their consumers. -/

namespace DovetailEthereum.Ballot

open Jaune

/-- Encode the uint8 choice and three one-byte Boolean fields in one EVM word. -/
def packed (choice : Fin 256) (a b c : Bool) : B256 :=
  (choice.val + 256 * Dovetail.Ethereum.Ballot.boolWord a +
    65536 * Dovetail.Ethereum.Ballot.boolWord b +
    16777216 * Dovetail.Ethereum.Ballot.boolWord c).toB256

set_option maxRecDepth 4096 in
/-- The Solidity choice mask clears exactly the low byte. -/
theorem clear_choice : ∀ (choice : Fin 256) (a b c : Bool),
    packed choice a b c &&& ~~~(255 : B256) = packed 0 a b c := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- Inserting a uint8 choice preserves all three Boolean fields. -/
theorem insert_choice : ∀ (choice : Fin 256) (a b c : Bool),
    packed 0 a b c ||| choice.val.toB256 = packed choice a b c := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The first signer write changes exactly the first Boolean field to true. -/
theorem set_first_signer : ∀ (choice : Fin 256) (a b c : Bool),
    (packed choice a b c &&& ~~~(65280 : B256)) ||| 256 = packed choice true b c := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The second signer write changes exactly the second Boolean field to true. -/
theorem set_second_signer : ∀ (choice : Fin 256) (a b c : Bool),
    (packed choice a b c &&& ~~~(16711680 : B256)) ||| 65536 = packed choice a true c := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The third signer write changes exactly the third Boolean field to true. -/
theorem set_third_signer : ∀ (choice : Fin 256) (a b c : Bool),
    (packed choice a b c &&& ~~~(4278190080 : B256)) ||| 16777216 = packed choice a b true := by
  decide +kernel

/-- Packing a model state agrees with the bytecode-facing four-field encoding. -/
theorem packed_model (state : Dovetail.Ethereum.Ballot.State) :
    (Dovetail.Ethereum.Ballot.packedResult state).toB256 =
      packed state.choice (state.signed 0) (state.signed 1) (state.signed 2) := rfl

end DovetailEthereum.Ballot
