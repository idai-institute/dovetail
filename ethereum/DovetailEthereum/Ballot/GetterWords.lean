import DovetailEthereum.Ballot.StorageBridge

/-! Model values and their canonical ABI word encodings. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

/-- The canonical ABI encoding of a Boolean as one EVM word. -/
def abiBool (value : Bool) : B256 := if value then 1 else 0

/-- The Solidity Boolean return wrapper preserves a canonical Boolean word. -/
theorem abiBool_canonical (value : Bool) :
    B256.eqCheck (B256.eqCheck (abiBool value) 0) 0 = abiBool value := by
  cases value <;> decide +kernel

/-- An address ABI word is unchanged by the compiled address mask. -/
theorem address_mask_canonical (address : Dovetail.Ethereum.Ballot.Address) :
    address.val.toB256 &&& (2 ^ 160 - 1 : Nat).toB256 = address.val.toB256 := by
  have bound : address.val < 2 ^ 256 := by have := address.isLt; omega
  apply B256.toNat_inj
  rw [Blanc.B256.toNat_and, B256.toNat_toB256_of_lt bound]
  change address.val &&& (2 ^ 160 - 1) = address.val
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt address.isLt]

/-- A model choice is unchanged by the compiled uint8 return mask. -/
theorem choice_mask_canonical (choice : Dovetail.Ethereum.Ballot.Choice) :
    choice.val.toB256 &&& 255 = choice.val.toB256 := by
  apply B256.toNat_inj
  rw [mask_byte, B256.toNat_toB256_of_lt (by have := choice.isLt; omega : choice.val < 2 ^ 256)]
  exact Nat.mod_eq_of_lt choice.isLt

/-- The choice getter's concrete word equals the model's bounded choice. -/
theorem packed_choice_value (state : Dovetail.Ethereum.Ballot.State) :
    (Dovetail.Ethereum.Ballot.packedResult state).toB256 &&& 255 = state.choice.val.toB256 := by
  apply B256.toNat_inj
  rw [packed_choice_word, B256.toNat_toB256_of_lt (by have := state.choice.isLt; omega)]

/-- The third address slot's upper byte decodes to the approved number of choices. -/
theorem packed_choices_value (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (chain : Nat) (valid : config.Valid chain) :
    ((Dovetail.Ethereum.Ballot.storage config state 3).toB256 / (2 ^ 160 : Nat).toB256 &&& 255) =
      config.choices.toB256 := by
  have bound : config.choices < 256 := by have := valid.2.2.2.2.2; omega
  apply B256.toNat_inj
  rw [mask_byte, B256.toNat_div (by decide), storage_value config state chain _ valid,
    B256.toNat_toB256_of_lt (by decide : 2 ^ 160 < 2 ^ 256),
    Dovetail.Ethereum.Ballot.packed_choices, Nat.mod_eq_of_lt bound,
    B256.toNat_toB256_of_lt (by omega : config.choices < 2 ^ 256)]

/-- The choice-count ABI return mask preserves the approved count. -/
theorem choices_mask_canonical (config : Dovetail.Ethereum.Ballot.Config)
    (chain : Nat) (valid : config.Valid chain) :
    config.choices.toB256 &&& 255 = config.choices.toB256 := by
  have bound : config.choices < 256 := by have := valid.2.2.2.2.2; omega
  apply B256.toNat_inj
  rw [mask_byte, B256.toNat_toB256_of_lt (by omega : config.choices < 2 ^ 256)]
  exact Nat.mod_eq_of_lt bound

/-- Each packed signer field decodes to the canonical Boolean word of the model flag. -/
theorem packed_signer_value (state : Dovetail.Ethereum.Ballot.State)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    ((Dovetail.Ethereum.Ballot.packedResult state).toB256 /
      (256 ^ (participant.val + 1)).toB256 &&& 255) = abiBool (state.signed participant) := by
  have fits : Dovetail.Ethereum.Ballot.packedResult state < 2 ^ 256 := by
    have := Dovetail.Ethereum.Ballot.packed_bound state
    omega
  have boolValue (flag : Bool) : (abiBool flag).toNat = Dovetail.Ethereum.Ballot.boolWord flag := by
    cases flag <;> rfl
  apply B256.toNat_inj
  rw [mask_byte, boolValue]
  fin_cases participant
  all_goals
    rw [B256.toNat_div (by decide), B256.toNat_toB256_of_lt fits]
  · exact Dovetail.Ethereum.Ballot.packed_signer state 0
  · exact Dovetail.Ethereum.Ballot.packed_signer state 1
  · exact Dovetail.Ethereum.Ballot.packed_signer state 2

end DovetailEthereum.Ballot
