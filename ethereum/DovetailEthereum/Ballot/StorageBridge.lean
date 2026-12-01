import DovetailEthereum.Ballot.Marks
import DovetailEthereum.Ballot.Specification

/-! Preservation of the model representation by concrete storage writes. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

/-- The model representation expressed directly on the persistent account world. -/
def RepresentsWorld (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (environment : Sevm) (world : Jaune.State) : Prop :=
  ∀ slot : B256, (world.get environment.currentTarget).stor.get slot =
    (Dovetail.Ethereum.Ballot.storage config state slot.toNat).toB256

/-- Frame-local fields do not affect the storage representation. -/
theorem represents_world {config : Dovetail.Ethereum.Ballot.Config} {state : Dovetail.Ethereum.Ballot.State}
    {environment : Sevm} {machine : Devm} :
    Represents config state environment machine ↔
      RepresentsWorld config state environment machine.state := Iff.rfl

/-- A concrete slot update preserves representation whenever the model changes
exactly that slot to the same value. -/
theorem represents_write {config : Dovetail.Ethereum.Ballot.Config} {before after : Dovetail.Ethereum.Ballot.State}
    {environment : Sevm} {world : Jaune.State} {key value : B256}
    (represented : RepresentsWorld config before environment world)
    (updated : value = (Dovetail.Ethereum.Ballot.storage config after key.toNat).toB256)
    (others : ∀ slot : B256, key ≠ slot →
      Dovetail.Ethereum.Ballot.storage config before slot.toNat = Dovetail.Ethereum.Ballot.storage config after slot.toNat) :
    RepresentsWorld config after environment
      (world.setStorVal environment.currentTarget key value) := by
  intro slot
  rw [State.setStorVal_get_self]
  by_cases equal : key = slot
  · subst slot
    exact (Stor.get_set_self _ _ _).trans updated
  · rw [Stor.get_set_ne _ equal, represented, others slot equal]

/-- Modular subtraction of two EVM words is zero exactly when they are equal. -/
theorem subtract_zero_iff (left right : B256) : left - right = 0 ↔ left = right := by
  constructor
  · intro zero
    have value := congrArg B256.toNat zero
    rw [B256.toNat_sub, B256.toNat_zero, Nat.lo] at value
    have leftBound := B256.toNat_lt left
    have rightBound := B256.toNat_lt right
    apply B256.toNat_inj
    omega
  · rintro rfl
    exact B256.sub_self _

/-- Reading a packed address discards exactly the upper 96 bits. -/
theorem address_value (value : B256) :
    (addressSlotReadWord value).toNat = value.toNat % 2 ^ 160 := by
  rw [addressSlotReadWord, Blanc.B256.toNat_and, Nat.and_comm]
  change value.toNat &&& (2 ^ 160 - 1) = value.toNat % 2 ^ 160
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Each participant storage slot decodes to its model address, including the
third address that shares its word with the choice count. -/
theorem participant_value (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (chain : Nat) (valid : config.Valid chain) (participant : Dovetail.Ethereum.Ballot.Participant) :
    addressSlotReadWord (Dovetail.Ethereum.Ballot.storage config state (participant.val + 1)).toB256 =
      (config.participants participant).val.toB256 := by
  apply B256.toNat_inj
  rw [address_value, storage_value config state chain _ valid,
    B256.toNat_toB256_of_lt (by have bound := (config.participants participant).isLt; omega)]
  fin_cases participant
  · exact Nat.mod_eq_of_lt (config.participants 0).isLt
  · exact Nat.mod_eq_of_lt (config.participants 1).isLt
  · exact Dovetail.Ethereum.Ballot.packed_participant config state

/-- Updating only signer flags changes no model storage slot except slot five. -/
theorem flags_other_slots (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (flags : Dovetail.Ethereum.Ballot.Participant → Bool) (slot : Nat) (other : slot ≠ 5) :
    Dovetail.Ethereum.Ballot.storage config state slot = Dovetail.Ethereum.Ballot.storage config {state with signed := flags} slot := by
  unfold Dovetail.Ethereum.Ballot.storage
  split <;> simp_all

/-- Writing the packed flags implements any model flag update with the same root
and choice, while preserving every other storage slot. -/
theorem represents_flags {config : Dovetail.Ethereum.Ballot.Config} {state : Dovetail.Ethereum.Ballot.State}
    {environment : Sevm} {world : Jaune.State}
    (represented : RepresentsWorld config state environment world)
    (flags : Dovetail.Ethereum.Ballot.Participant → Bool) :
    RepresentsWorld config {state with signed := flags} environment
      (world.setStorVal environment.currentTarget 5
        (Dovetail.Ethereum.Ballot.packedResult {state with signed := flags}).toB256) := by
  apply represents_write represented rfl
  intro slot other
  apply flags_other_slots
  intro equal
  apply other
  apply B256.toNat_inj
  exact equal.symm

/-- The byte mask for one of the three one-byte signer fields. -/
def signerMask (participant : Dovetail.Ethereum.Ballot.Participant) : B256 :=
  if participant = 0 then 65280 else if participant = 1 then 16711680 else 4278190080

/-- The bit encoding true in one of the three signer fields. -/
def signerBit (participant : Dovetail.Ethereum.Ballot.Participant) : B256 :=
  if participant = 0 then 256 else if participant = 1 then 65536 else 16777216

/-- EVM word encoding is injective on model addresses. -/
theorem address_encoding_injective :
    Function.Injective (fun address : Dovetail.Ethereum.Ballot.Address => address.val.toB256) := by
  intro a b equal
  apply Fin.ext
  have same := congrArg B256.toNat equal
  have aBound := a.isLt
  have bBound := b.isLt
  simpa only [B256.toNat_toB256_of_lt (by omega : a.val < 2 ^ 256),
    B256.toNat_toB256_of_lt (by omega : b.val < 2 ^ 256)] using same

/-- Each concrete flag write implements the corresponding Boolean update. -/
theorem signer_write_packed (state : Dovetail.Ethereum.Ballot.State)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    signerBit participant ||| (~~~(signerMask participant) &&&
      (Dovetail.Ethereum.Ballot.packedResult state).toB256) =
    (Dovetail.Ethereum.Ballot.packedResult
      {state with signed := Function.update state.signed participant true}).toB256 := by
  rw [Blanc.B256.and_comm, Blanc.B256.or_comm, packed_model, packed_model]
  fin_cases participant <;> simp only [signerBit, signerMask] <;>
    norm_num [Function.update]
  · exact set_first_signer _ _ _ _
  · exact set_second_signer _ _ _ _
  · exact set_third_signer _ _ _ _

/-- A concrete conditional flag write refines the model update for exactly the
matching sender, including preservation of all other storage slots. -/
theorem mark_represents {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {environment : Sevm} {world : Jaune.State}
    (chain : Nat) (valid : config.Valid chain)
    (sender : Dovetail.Ethereum.Ballot.Address)
    (caller : environment.caller.toB256 = sender.val.toB256)
    (represented : RepresentsWorld config state environment world)
    (participant : Dovetail.Ethereum.Ballot.Participant) :
    RepresentsWorld config
      (if sender = config.participants participant then
        {state with signed := Function.update state.signed participant true} else state)
      environment (markWorld environment world (participant.val + 1).toB256
        (signerMask participant) (signerBit participant)) := by
  have slotBound : participant.val + 1 < 2 ^ 256 := by have bound := participant.isLt; omega
  have account := represented (participant.val + 1).toB256
  rw [B256.toNat_toB256_of_lt slotBound] at account
  have condition : environment.caller.toB256 - addressSlotReadWord
      ((world.get environment.currentTarget).stor.get (participant.val + 1).toB256) = 0 ↔
      sender = config.participants participant := by
    rw [subtract_zero_iff, caller, account, participant_value config state chain valid]
    exact ⟨fun equal => address_encoding_injective equal,
      congrArg (fun a : Dovetail.Ethereum.Ballot.Address => a.val.toB256)⟩
  unfold markWorld
  by_cases matched : sender = config.participants participant
  · rw [ite_eq_left matched, ite_eq_left (condition.mpr matched)]
    have stored := represented 5
    change (world.get environment.currentTarget).stor.get 5 =
      (Dovetail.Ethereum.Ballot.packedResult state).toB256 at stored
    rw [stored, signer_write_packed]
    exact represents_flags represented _
  · rw [ite_eq_right matched, ite_eq_right (fun equal => matched (condition.mp equal))]
    exact represented

end DovetailEthereum.Ballot
