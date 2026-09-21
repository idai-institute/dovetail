import Dovetail.Consensus.Bitcoin.ModularCertificate
import Dovetail.Consensus.Bitcoin.Secp256k1

/-! Kernel-reconstructed Lucas/Pratt primality certificates for secp256k1's
field modulus and scalar modulus. These are closed arithmetic proofs, without
primality axioms or native-decision trust. They do not yet establish the curve
cardinality, executable group correspondence, or signature unforgeability.
Certificate data is adapted from the attributed Apache-2.0 source below. -/
open Dovetail.Consensus.Bitcoin.ModularCertificate


/-
Adapted from KeyAIGit/ecdlp-lean-verification, commit
abd3fa3a82d8e97b1e777aafa3b7374f6fe776fe, under Apache License 2.0.
See third_party/ecdlp-lean-verification/NOTICE.md and LICENSE.
Modified to reconstruct arithmetic proofs under Lean 4.19, without native-decision trust.
-/

/-! Reconstruct the certificate with bounded modular powers. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Dovetail.Consensus.Bitcoin.Secp.PrimeP
open Nat

theorem pr_13331831 : Nat.Prime 13331831 := by
  refine lucas_primality 13331831 (13 : ZMod 13331831) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (13331831 : ℕ) - 1 = 2 ^ 1 * (5 ^ 1 * (971 ^ 1 * (1373 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 971 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1373 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_173378833005251801 : Nat.Prime 173378833005251801 := by
  refine lucas_primality 173378833005251801 (6 : ZMod 173378833005251801) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (173378833005251801 : ℕ) - 1 = 2 ^ 3 * (5 ^ 2 * (2621 ^ 1 * (24809 ^ 1 * (13331831 ^ 1)))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2621 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 24809 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rw [(Nat.prime_dvd_prime_iff_eq hq pr_13331831).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_22149492674086928081353 : Nat.Prime 22149492674086928081353 := by
  refine lucas_primality 22149492674086928081353 (5 : ZMod 22149492674086928081353) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (22149492674086928081353 : ℕ) - 1 = 2 ^ 3 * (3 ^ 1 * (5323 ^ 1 * (173378833005251801 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5323 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq pr_173378833005251801).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_132896956044521568488119 : Nat.Prime 132896956044521568488119 := by
  refine lucas_primality 132896956044521568488119 (6 : ZMod 132896956044521568488119) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (132896956044521568488119 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (22149492674086928081353 ^ 1)) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rw [(Nat.prime_dvd_prime_iff_eq hq pr_22149492674086928081353).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_107590001 : Nat.Prime 107590001 := by
  refine lucas_primality 107590001 (3 : ZMod 107590001) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (107590001 : ℕ) - 1 = 2 ^ 4 * (5 ^ 4 * (7 ^ 1 * (29 ^ 1 * (53 ^ 1)))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 29 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 53 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_1206781 : Nat.Prime 1206781 := by
  refine lucas_primality 1206781 (10 : ZMod 1206781) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (1206781 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (20113 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 20113 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_7240687 : Nat.Prime 7240687 := by
  refine lucas_primality 7240687 (3 : ZMod 7240687) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (7240687 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (1206781 ^ 1)) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rw [(Nat.prime_dvd_prime_iff_eq hq pr_1206781).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_255515944373312847190720520512484175977 : Nat.Prime 255515944373312847190720520512484175977 := by
  refine lucas_primality 255515944373312847190720520512484175977 (3 : ZMod 255515944373312847190720520512484175977) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (255515944373312847190720520512484175977 : ℕ) - 1 = 2 ^ 3 * (7 ^ 2 * (11 ^ 1 * (1627 ^ 1 * (2657 ^ 1 * (4423 ^ 1 * (96557 ^ 1 * (41201 ^ 1 * (107590001 ^ 1 * (7240687 ^ 1))))))))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1627 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2657 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
          ·
            rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 4423 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
            ·
              rcases (Nat.Prime.dvd_mul hq).mp h with h | h
              · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 96557 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
              ·
                rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 41201 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
                ·
                  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
                  · rw [(Nat.prime_dvd_prime_iff_eq hq pr_107590001).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
                  ·
                    rw [(Nat.prime_dvd_prime_iff_eq hq pr_7240687).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_205115282021455665897114700593932402728804164701536103180137503955397371 : Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  refine lucas_primality 205115282021455665897114700593932402728804164701536103180137503955397371 (10 : ZMod 205115282021455665897114700593932402728804164701536103180137503955397371) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (205115282021455665897114700593932402728804164701536103180137503955397371 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (29 ^ 2 * (31 ^ 1 * (7723 ^ 1 * (132896956044521568488119 ^ 1 * (255515944373312847190720520512484175977 ^ 1))))))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 29 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 31 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
          ·
            rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7723 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
            ·
              rcases (Nat.Prime.dvd_mul hq).mp h with h | h
              · rw [(Nat.prime_dvd_prime_iff_eq hq pr_132896956044521568488119).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
              ·
                rw [(Nat.prime_dvd_prime_iff_eq hq pr_255515944373312847190720520512484175977).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_115792089237316195423570985008687907853269984665640564039457584007908834671663 : Nat.Prime 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
  refine lucas_primality 115792089237316195423570985008687907853269984665640564039457584007908834671663 (3 : ZMod 115792089237316195423570985008687907853269984665640564039457584007908834671663) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (115792089237316195423570985008687907853269984665640564039457584007908834671663 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (7 ^ 1 * (13441 ^ 1 * (205115282021455665897114700593932402728804164701536103180137503955397371 ^ 1)))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13441 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rw [(Nat.prime_dvd_prime_iff_eq hq pr_205115282021455665897114700593932402728804164701536103180137503955397371).mp (hq.dvd_of_dvd_pow h)]; bounded_pow


end Dovetail.Consensus.Bitcoin.Secp.PrimeP

/-
Adapted from KeyAIGit/ecdlp-lean-verification, commit
abd3fa3a82d8e97b1e777aafa3b7374f6fe776fe, under Apache License 2.0.
See third_party/ecdlp-lean-verification/NOTICE.md and LICENSE.
Modified to reconstruct arithmetic proofs under Lean 4.19, without native-decision trust.
-/

/-! Reconstruct the certificate with bounded modular powers. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Dovetail.Consensus.Bitcoin.Secp.PrimeN
open Nat

theorem pr_4681609 : Nat.Prime 4681609 := by
  refine lucas_primality 4681609 (23 : ZMod 4681609) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (4681609 : ℕ) - 1 = 2 ^ 3 * (3 ^ 1 * (97 ^ 1 * (2011 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 97 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2011 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_107361793816595537 : Nat.Prime 107361793816595537 := by
  refine lucas_primality 107361793816595537 (3 : ZMod 107361793816595537) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (107361793816595537 : ℕ) - 1 = 2 ^ 4 * (16699 ^ 1 * (85831 ^ 1 * (4681609 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 16699 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 85831 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq pr_4681609).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_44706919 : Nat.Prime 44706919 := by
  refine lucas_primality 44706919 (6 : ZMod 44706919) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (44706919 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (797 ^ 1 * (9349 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 797 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 9349 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_174723607534414371449 : Nat.Prime 174723607534414371449 := by
  refine lucas_primality 174723607534414371449 (3 : ZMod 174723607534414371449) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (174723607534414371449 : ℕ) - 1 = 2 ^ 3 * (17 ^ 1 * (59 ^ 1 * (4051 ^ 1 * (120233 ^ 1 * (44706919 ^ 1))))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 17 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 59 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 4051 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 120233 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
          ·
            rw [(Nat.prime_dvd_prime_iff_eq hq pr_44706919).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_545358713 : Nat.Prime 545358713 := by
  refine lucas_primality 545358713 (5 : ZMod 545358713) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (545358713 : ℕ) - 1 = 2 ^ 3 * (41 ^ 1 * (59 ^ 1 * (28181 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 41 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 59 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 28181 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_1627771 : Nat.Prime 1627771 := by
  refine lucas_primality 1627771 (3 : ZMod 1627771) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (1627771 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (29 ^ 1 * (1871 ^ 1)))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 29 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1871 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_297159362677 : Nat.Prime 297159362677 := by
  refine lucas_primality 297159362677 (2 : ZMod 297159362677) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (297159362677 : ℕ) - 1 = 2 ^ 2 * (3 ^ 2 * (11 ^ 1 * (461 ^ 1 * (1627771 ^ 1)))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 461 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rw [(Nat.prime_dvd_prime_iff_eq hq pr_1627771).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_29047611873442575647497758179 : Nat.Prime 29047611873442575647497758179 := by
  refine lucas_primality 29047611873442575647497758179 (2 : ZMod 29047611873442575647497758179) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (29047611873442575647497758179 : ℕ) - 1 = 2 ^ 1 * (293 ^ 1 * (305873 ^ 1 * (545358713 ^ 1 * (297159362677 ^ 1)))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 293 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 305873 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq pr_545358713).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rw [(Nat.prime_dvd_prime_iff_eq hq pr_297159362677).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_341948486974166000522343609283189 : Nat.Prime 341948486974166000522343609283189 := by
  refine lucas_primality 341948486974166000522343609283189 (2 : ZMod 341948486974166000522343609283189) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (341948486974166000522343609283189 : ℕ) - 1 = 2 ^ 2 * (3 ^ 3 * (109 ^ 1 * (29047611873442575647497758179 ^ 1))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 109 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rw [(Nat.prime_dvd_prime_iff_eq hq pr_29047611873442575647497758179).mp (hq.dvd_of_dvd_pow h)]; bounded_pow

theorem pr_115792089237316195423570985008687907852837564279074904382605163141518161494337 : Nat.Prime 115792089237316195423570985008687907852837564279074904382605163141518161494337 := by
  refine lucas_primality 115792089237316195423570985008687907852837564279074904382605163141518161494337 (7 : ZMod 115792089237316195423570985008687907852837564279074904382605163141518161494337) (by bounded_pow) ?_
  intro q hq hqd
  rw [show (115792089237316195423570985008687907852837564279074904382605163141518161494337 : ℕ) - 1 = 2 ^ 6 * (3 ^ 1 * (149 ^ 1 * (631 ^ 1 * (107361793816595537 ^ 1 * (174723607534414371449 ^ 1 * (341948486974166000522343609283189 ^ 1)))))) by norm_num] at hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
  ·
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
    ·
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 149 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
      ·
        rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 631 by norm_num)).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
        ·
          rcases (Nat.Prime.dvd_mul hq).mp h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hq pr_107361793816595537).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
          ·
            rcases (Nat.Prime.dvd_mul hq).mp h with h | h
            · rw [(Nat.prime_dvd_prime_iff_eq hq pr_174723607534414371449).mp (hq.dvd_of_dvd_pow h)]; bounded_pow
            ·
              rw [(Nat.prime_dvd_prime_iff_eq hq pr_341948486974166000522343609283189).mp (hq.dvd_of_dvd_pow h)]; bounded_pow


end Dovetail.Consensus.Bitcoin.Secp.PrimeN

namespace Dovetail.Consensus.Bitcoin.Secp256k1

/-- Primality of the field modulus used by the executable curve arithmetic. -/
theorem p_prime : Nat.Prime p := Secp.PrimeP.pr_115792089237316195423570985008687907853269984665640564039457584007908834671663

/-- Primality of the scalar modulus; curve order/cardinality is a separate claim. -/
theorem n_prime : Nat.Prime n := Secp.PrimeN.pr_115792089237316195423570985008687907852837564279074904382605163141518161494337

end Dovetail.Consensus.Bitcoin.Secp256k1

