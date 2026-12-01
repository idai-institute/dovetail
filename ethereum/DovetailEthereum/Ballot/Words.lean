import Dovetail.Ethereum.BallotStorage
import Jaune.WordFacts
import Blanc.CommonProofs.MemImage
import Mathlib.Data.Nat.Bitwise

/-! Lossless bridges between the model's bounded naturals and Jaune EVM words. -/

namespace DovetailEthereum.Ballot

open Jaune

/-- Encoding a model word as an EVM word preserves its natural value. -/
theorem word_value (value : Dovetail.Ethereum.Ballot.Word) :
    value.val.toB256.toNat = value.val :=
  B256.toNat_toB256_of_lt value.isLt

/-- Distinct model words cannot become the same EVM word. -/
theorem word_encoding_injective :
    Function.Injective (fun value : Dovetail.Ethereum.Ballot.Word => value.val.toB256) := by
  intro a b same
  apply Fin.ext
  have values := congrArg B256.toNat same
  simpa only [word_value] using values

/-- Every occupied or unoccupied model slot fits in an EVM word for valid parameters. -/
theorem storage_fits (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (chain slot : Nat)
    (valid : config.Valid chain) :
    Dovetail.Ethereum.Ballot.storage config state slot < 2 ^ 256 := by
  have spec := config.specification.isLt
  have p0 := (config.participants 0).isLt
  have p1 := (config.participants 1).isLt
  have p2 := (config.participants 2).isLt
  have choices := valid.2.2.2.2.2
  have root := state.root.isLt
  have packed := Dovetail.Ethereum.Ballot.packed_bound state
  unfold Dovetail.Ethereum.Ballot.storage
  split <;> omega

/-- Valid model storage is not silently truncated by the EVM word encoding. -/
theorem storage_value (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (chain slot : Nat)
    (valid : config.Valid chain) :
    (Dovetail.Ethereum.Ballot.storage config state slot).toB256.toNat =
      Dovetail.Ethereum.Ballot.storage config state slot :=
  B256.toNat_toB256_of_lt (storage_fits config state chain slot valid)

/-- EVM masking by 0xff extracts the same low byte as natural-number remainder. -/
theorem mask_byte (value : B256) :
    (value &&& 255).toNat = value.toNat % 256 := by
  rw [Blanc.B256.toNat_and]
  change value.toNat &&& (2 ^ 8 - 1) = value.toNat % 2 ^ 8
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- The compiled choice getter recovers the model's choice from its packed word. -/
theorem packed_choice_word (state : Dovetail.Ethereum.Ballot.State) :
    ((Dovetail.Ethereum.Ballot.packedResult state).toB256 &&& 255).toNat =
      state.choice.val := by
  rw [mask_byte, B256.toNat_toB256_of_lt]
  · exact Dovetail.Ethereum.Ballot.packed_choice state
  · have bound := Dovetail.Ethereum.Ballot.packed_bound state
    omega

end DovetailEthereum.Ballot
