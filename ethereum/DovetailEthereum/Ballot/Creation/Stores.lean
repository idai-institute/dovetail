import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Creation.Storage
import Blanc.Lift.AccumulatedWalk

/-! The executed constructor stores establish the approved empty registry. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem word_and_zero (word : B256) : word &&& 0 = 0 := by
  apply B256.toNat_inj
  rw [Blanc.B256.toNat_and, B256.toNat_zero, Nat.and_zero]

private theorem word_or_zero (word : B256) : word ||| 0 = word := by
  apply B256.toNat_inj
  rw [Blanc.B256.toNat_or, B256.toNat_zero, Nat.or_zero]

private theorem word_zero_and (word : B256) : (0 : B256) &&& word = 0 := by
  rw [Blanc.B256.and_comm, word_and_zero]

private theorem word_zero_or (word : B256) : (0 : B256) ||| word = word := by
  rw [Blanc.B256.or_comm, word_or_zero]

private theorem address_word_canonical_left (address : Dovetail.Ethereum.Ballot.Address) :
    (2 ^ 160 - 1 : Nat).toB256 &&& address.val.toB256 = address.val.toB256 := by
  rw [Blanc.B256.and_comm, address_word_canonical]

private theorem word_mul_comm (left right : B256) : left * right = right * left := by
  apply B256.toNat_inj
  simp only [B256.toNat_mul, Nat.mul_comm]

private theorem empty_read (slot : B256) : Stor.empty.get slot = 0 := by
  simp [Stor.get, Stor.empty]

/-- The actual four constructor stores initialize every slot and return the verified runtime. -/
theorem constructor_stores (config : Dovetail.Ethereum.Ballot.Config)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat}
    (fork : SupportedFork environment.benvStat.fork)
    (valid : config.Valid environment.benvStat.chainId.toNat)
    (codeMatches : environment.code = inputCode config)
    (empty : before.getStor environment.currentTarget = Stor.empty)
    (execution : SFunc.Run cert.prog environment
      (St before [config.choices.toB256, (config.participants 2).val.toB256,
        (config.participants 1).val.toB256, (config.participants 0).val.toB256,
        config.specification.val.toB256] memory gas) t_0244_c7 (.halted after)) :
    after.getStor environment.currentTarget = initialStorage config ∧
      after.output = DovetailEthereum.Ballot.code.toList := by
  have run := SFunc.Run.cut execution
  unfold t_0244_c7 at run
  winv 5 at run
  bstep run
  winv 2 at run
  bstep run
  winv 20 at run
  bstep run
  winv 2 at run
  bstep run
  winv 13 at run
  bstep run
  winv 2 at run
  bstep run
  winv 27 at run
  bstep run
  winv 1 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[9]? = some t_032a_c9 from rfl) run
  have effect := constructor_return config codeMatches (SFunc.RunCut.uncut run)
  refine ⟨?_, effect.2⟩
  rw [effect.1]
  simp only [writeStorage_getStor_self, readStorage_getStor, empty]
  simp only [getStorVal_eq_getStor, writeStorage_getStor_self, readStorage_getStor, empty,
    show Bytes.toB256 [0] = (0 : B256) from rfl,
    show Bytes.toB256 [1] = (1 : B256) from rfl,
    show Bytes.toB256 [2] = (2 : B256) from rfl,
    show Bytes.toB256 [3] = (3 : B256) from rfl,
    show Bytes.toB256 [255] = (255 : B256) from rfl,
    show ((2 ^ 160 : Nat).toB256 - 1) =
      (2 ^ 160 - 1 : Nat).toB256 from rfl,
    show ((1 : B256) <<< (Bytes.toB256 [160]).toNat) = (2 ^ 160 : Nat).toB256 from rfl,
    Stor.get_set_ne _ (by decide : (0 : B256) ≠ 1),
    Stor.get_set_ne _ (by decide : (1 : B256) ≠ 2),
    Stor.get_set_ne _ (by decide : (0 : B256) ≠ 2),
    Stor.get_set_ne _ (by decide : (2 : B256) ≠ 3),
    Stor.get_set_ne _ (by decide : (1 : B256) ≠ 3),
    Stor.get_set_ne _ (by decide : (0 : B256) ≠ 3), empty_read,
    word_and_zero, word_zero_and, word_or_zero, word_zero_or,
    address_word_canonical_left, choices_word_canonical config environment.benvStat.chainId.toNat valid]
  rw [word_mul_comm, packed_configuration config environment.benvStat.chainId.toNat valid]
  rfl

end DovetailEthereum.Ballot.Creation
