import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-! Bounded modular certificate arithmetic. The tail-recursive evaluator
computes an accumulator times a modular power using at most `fuel` squaring
steps. Its universal correctness theorem justifies kernel evaluation of the
large Lucas/Pratt certificate exponents without constructing ordinary powers.
The exported tactic has no ordinary-power normalization fallback. -/
namespace Dovetail.Consensus.Bitcoin.ModularCertificate

def powerFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, acc, _, _ => acc % m
  | fuel + 1, m, acc, a, e =>
      if e = 0 then acc % m else
      powerFuel fuel m (if e % 2 = 0 then acc else acc * a % m) (a * a % m) (e / 2)

theorem powerFuel_correct (fuel m acc a e : ℕ) (bound : e < 2 ^ fuel) :
    powerFuel fuel m acc a e = acc * a ^ e % m := by
  induction fuel generalizing acc a e with
  | zero =>
      have he : e = 0 := by simpa using bound
      subst e
      simp [powerFuel]
  | succ fuel ih =>
      by_cases he : e = 0
      · subst e; simp [powerFuel]
      · have half : e / 2 < 2 ^ fuel := by rw [pow_succ] at bound; omega
        rw [powerFuel, if_neg he, ih _ _ _ half]
        by_cases even : e % 2 = 0
        · simp only [if_pos even]
          rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_pow, ← pow_add]
          have parity : e / 2 + e / 2 = e := by omega
          rw [parity]
        · simp only [if_neg even]
          rw [Nat.mul_mod, ← Nat.pow_mod, Nat.mod_mod, ← Nat.mul_mod,
            mul_pow, ← pow_add]
          rw [mul_assoc, ← pow_succ']
          have parity : e / 2 + e / 2 + 1 = e := by omega
          rw [parity]

theorem powerFuel_cast (fuel m a e : ℕ) (bound : e < 2 ^ fuel) :
    (a : ZMod m) ^ e = (powerFuel fuel m 1 a e : ZMod m) := by
  rw [powerFuel_correct fuel m 1 a e bound]
  simp [ZMod.natCast_mod]

theorem power_eq_of_certificate (m a e : ℕ) (bound : e < 2 ^ 256)
    (certificate : (powerFuel 256 m 1 a e : ZMod m) = 1) : (a : ZMod m) ^ e = 1 := by
  rw [powerFuel_cast 256 m a e bound]
  exact certificate

theorem power_ne_of_certificate (m a e : ℕ) (bound : e < 2 ^ 256)
    (certificate : (powerFuel 256 m 1 a e : ZMod m) ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  rw [powerFuel_cast 256 m a e bound]
  exact certificate

macro "bounded_pow" : tactic => `(tactic| first
  | exact power_eq_of_certificate _ _ _ (by decide +kernel) (by decide +kernel)
  | exact power_ne_of_certificate _ _ _ (by decide +kernel) (by decide +kernel))


end Dovetail.Consensus.Bitcoin.ModularCertificate
