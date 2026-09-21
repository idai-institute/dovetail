import Dovetail.Consensus.Bitcoin.Secp256k1

/-! Correctness of the binary modular exponentiation used by the concrete
signature verifier. This is an arithmetic theorem for every modulus, and does
not assume or assert secp256k1 primality or signature security. -/
namespace Dovetail.Consensus.Bitcoin.Secp256k1

theorem powMod_eq (a modulus exponent : ℕ) : powMod a modulus exponent = a ^ exponent % modulus := by
  induction exponent using Nat.strong_induction_on with
  | h exponent ih =>
      cases exponent with
      | zero => simp [powMod]
      | succ k =>
          rw [powMod, ih ((k + 1) / 2) (Nat.div_lt_self (by omega) (by omega))]
          by_cases he : (k + 1) % 2 = 0
          · simp only [if_pos he, ← Nat.mul_mod]
            rw [← pow_add]
            congr 2
            omega
          · simp only [if_neg he]
            rw [← Nat.mul_mod (a ^ ((k + 1) / 2)) (a ^ ((k + 1) / 2)) modulus]
            rw [Nat.mod_mul_mod]
            rw [← pow_add, ← pow_succ]
            congr 2
            omega

theorem powMod_bound (a modulus exponent : ℕ) (hm : 0 < modulus) :
    powMod a modulus exponent < modulus := by rw [powMod_eq]; exact Nat.mod_lt _ hm

end Dovetail.Consensus.Bitcoin.Secp256k1
