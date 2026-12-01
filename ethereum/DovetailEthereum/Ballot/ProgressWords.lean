import DovetailEthereum.Ballot.Inputs
import DovetailEthereum.Ballot.GetterWords

/-! Concrete ABI guards for gas-bounded canonical calls. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

set_option maxRecDepth 4096

private theorem small_high_bit (n : Nat) (bound : n ≤ 1_048_576) :
    n.toB256.highBit = false := by
  have small : n < 2 ^ 128 := by omega
  change UInt64.highBit ((n >>> 128) >>> 64).toUInt64 = false
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
  rfl

private theorem small_sign_mask (n : Nat) (bound : n ≤ 1_048_576) :
    n.toB256 &&& (B256.max >>> 1) = n.toB256 := by
  have fits : n < 2 ^ 256 := by omega
  have small : n < 2 ^ 255 := by omega
  have mask : B256.max >>> 1 = (2 ^ 255 - 1 : Nat).toB256 := by decide +kernel
  apply B256.toNat_inj
  rw [mask, Blanc.B256.toNat_and, B256.toNat_toB256_of_lt fits,
    B256.toNat_toB256_of_lt (by decide : 2 ^ 255 - 1 < 2 ^ 256)]
  exact (Nat.and_two_pow_sub_one_eq_mod n 255).trans (Nat.mod_eq_of_lt small)

/-- The decoder's signed length comparison accepts the bounded nonnegative ABI payload length. -/
theorem bounded_signed_length_guard (n : Nat) (lower : 68 ≤ n) (upper : n ≤ 1_048_576) :
    B256.sltCheck (n.toB256 - 4) 64 = 0 := by
  have small : n < 2 ^ 256 := by omega
  have sub : n.toB256 - 4 = (n - 4).toB256 :=
    Nat.toB256_sub_toB256 (b := 4) (by omega) small
  have count : n - 4 ≤ 1_048_576 := by omega
  have noLess : ¬ (n - 4).toB256 < (64 : B256) := by
    intro order
    have order := B256.toNat_lt_toNat order
    rw [B256.toNat_toB256_of_lt (by omega : n - 4 < 2 ^ 256)] at order
    change n - 4 < 64 at order
    omega
  rw [sub]
  unfold B256.sltCheck
  apply ite_eq_right
  simp only [B256.Slt, small_high_bit (n - 4) count,
    show (64 : B256).highBit = false from rfl, small_sign_mask (n - 4) count,
    show (64 : B256) &&& (B256.max >>> 1) = 64 from rfl]
  simpa using noLess

/-- Canonical calldata always includes both complete ABI words. -/
theorem calldata_length {environment : Sevm} {call : Dovetail.Ethereum.Ballot.Attestation}
    {suffix : Bytes} (data : environment.data = calldata call suffix) :
    environment.data.length = 68 + suffix.length := by
  rw [data]
  simp only [calldata, List.length_append, List.length_cons, List.length_nil, B256.length_toBytes]

/-- Bounded canonical calldata satisfies the public dispatcher and signed ABI length guards. -/
theorem calldata_length_guards {environment : Sevm} {call : Dovetail.Ethereum.Ballot.Attestation}
    {suffix : Bytes} (data : environment.data = calldata call suffix)
    (upper : environment.data.length ≤ 1_048_576) :
    B256.ltCheck environment.data.length.toB256 4 = 0 ∧
      B256.sltCheck (environment.data.length.toB256 - 4) 64 = 0 := by
  have lower : 68 ≤ environment.data.length := by rw [calldata_length data]; omega
  refine ⟨B256.ltCheck_eq_zero_of_toNat_le ?_, bounded_signed_length_guard _ lower upper⟩
  rw [B256.toNat_toB256_of_lt (by omega : environment.data.length < 2 ^ 256)]
  change 4 ≤ environment.data.length
  omega

end DovetailEthereum.Ballot
