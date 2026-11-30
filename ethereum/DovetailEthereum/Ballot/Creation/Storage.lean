import DovetailEthereum.Ballot.StorageBridge
import Blanc.WordArithmetic
import DovetailEthereum.Ballot.Creation.Return

/-! Concrete constructor stores establish the complete empty-registry representation. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc Blanc.Lift

/-- The four occupied configuration slots installed in initially empty storage. -/
def initialStorage (config : Dovetail.Ethereum.Ballot.Config) : Stor :=
  (((Stor.empty.set 0 config.specification.val.toB256).set 1
    (config.participants 0).val.toB256).set 2 (config.participants 1).val.toB256).set 3
      ((config.participants 2).val + 2 ^ 160 * config.choices).toB256

/-- The constructor's four stores represent the complete empty model, including untouched slots. -/
theorem initialStorage_represents (config : Dovetail.Ethereum.Ballot.Config) (slot : B256) :
    (initialStorage config).get slot = (Dovetail.Ethereum.Ballot.storage config {} slot.toNat).toB256 := by
  by_cases zero : slot = 0
  · subst slot
    simp only [initialStorage, Stor.get_set_ne _ (by decide : (3 : B256) ≠ 0),
      Stor.get_set_ne _ (by decide : (2 : B256) ≠ 0),
      Stor.get_set_ne _ (by decide : (1 : B256) ≠ 0), Stor.get_set_self]
    rfl
  by_cases one : slot = 1
  · subst slot
    simp only [initialStorage, Stor.get_set_ne _ (by decide : (3 : B256) ≠ 1),
      Stor.get_set_ne _ (by decide : (2 : B256) ≠ 1), Stor.get_set_self]
    rfl
  by_cases two : slot = 2
  · subst slot
    simp only [initialStorage, Stor.get_set_ne _ (by decide : (3 : B256) ≠ 2), Stor.get_set_self]
    rfl
  by_cases three : slot = 3
  · subst slot
    rw [initialStorage, Stor.get_set_self]
    rfl
  have n0 : slot.toNat ≠ 0 := fun h => zero (B256.toNat_inj _ _ h)
  have n1 : slot.toNat ≠ 1 := fun h => one (B256.toNat_inj _ _ h)
  have n2 : slot.toNat ≠ 2 := fun h => two (B256.toNat_inj _ _ h)
  have n3 : slot.toNat ≠ 3 := fun h => three (B256.toNat_inj _ _ h)
  simp only [initialStorage, Stor.get_set_ne _ (Ne.symm three), Stor.get_set_ne _ (Ne.symm two),
    Stor.get_set_ne _ (Ne.symm one), Stor.get_set_ne _ (Ne.symm zero)]
  unfold Dovetail.Ethereum.Ballot.storage
  split <;> simp_all [Stor.get, Stor.empty, Dovetail.Ethereum.Ballot.packedResult, Dovetail.Ethereum.Ballot.boolWord] <;> rfl

/-- Masking an encoded model address preserves every one of its bits. -/
theorem address_word_canonical (address : Dovetail.Ethereum.Ballot.Address) :
    address.val.toB256 &&& (2 ^ 160 - 1 : Nat).toB256 = address.val.toB256 := by
  have bound : address.val < 2 ^ 256 := by have := address.isLt; omega
  apply B256.toNat_inj
  rw [Blanc.B256.toNat_and, B256.toNat_toB256_of_lt bound]
  change address.val &&& (2 ^ 160 - 1) = address.val
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt address.isLt]

/-- The approved choice count fits its constructor's uint8 field. -/
theorem choices_word_canonical (config : Dovetail.Ethereum.Ballot.Config)
    (chain : Nat) (valid : config.Valid chain) :
    config.choices.toB256 &&& 255 = config.choices.toB256 := by
  have bound : config.choices < 256 := by have := valid.2.2.2.2.2; omega
  apply B256.toNat_inj
  rw [mask_byte, B256.toNat_toB256_of_lt (by omega : config.choices < 2 ^ 256)]
  exact Nat.mod_eq_of_lt bound

/-- Combining the low address and high choice count matches Solidity's packed configuration slot. -/
theorem packed_configuration (config : Dovetail.Ethereum.Ballot.Config)
    (chain : Nat) (valid : config.Valid chain) :
    (config.participants 2).val.toB256 ||| (config.choices.toB256 * (2 ^ 160 : Nat).toB256) =
      ((config.participants 2).val + 2 ^ 160 * config.choices).toB256 := by
  have addressBound := (config.participants 2).isLt
  have choicesBound := valid.2.2.2.2.2
  have choicesFit : config.choices < 2 ^ 256 := by omega
  have addressFit : (config.participants 2).val < 2 ^ 256 := by omega
  have productFit : config.choices * 2 ^ 160 < 2 ^ 256 := by omega
  have packedFit : (config.participants 2).val + 2 ^ 160 * config.choices < 2 ^ 256 := by omega
  apply B256.toNat_inj
  rw [Blanc.B256.toNat_or, B256.toNat_mul,
    B256.toNat_toB256_of_lt choicesFit, B256.toNat_toB256_of_lt addressFit,
    B256.toNat_toB256_of_lt (by decide : 2 ^ 160 < 2 ^ 256),
    Nat.lo_eq_of_lt productFit, B256.toNat_toB256_of_lt packedFit]
  rw [Nat.mul_comm config.choices, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt addressBound]
  omega

end DovetailEthereum.Ballot.Creation
