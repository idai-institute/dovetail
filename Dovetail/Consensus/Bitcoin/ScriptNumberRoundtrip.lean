import Dovetail.Consensus.Bitcoin.ScriptNumbers
import Mathlib.Tactic.Ring

/-! Unbounded signed-magnitude Script-number encoding. These theorems concern
the executable encoder and decoder; operand length limits remain explicit in
`number`. No machine-integer bound is imposed on the mathematical integers. -/
namespace Dovetail.Consensus.Bitcoin.Script

theorem readLE_append_byte (bytes : Bytes) (last : UInt8) :
    readLE (bytes ++ [last]) = readLE bytes + last.toNat * 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [readLE]
  | cons b bs ih =>
      change b.toNat + 256 * readLE (bs ++ [last]) =
        b.toNat + 256 * readLE bs + last.toNat * 256 ^ (bs.length + 1)
      rw [ih, pow_succ]
      ring

theorem magnitude_eq_nil_iff (n : ℕ) : magnitude n = [] ↔ n = 0 := by
  constructor
  · intro h
    have hn := readLE_magnitude n
    simpa [h, readLE] using hn.symm
  · rintro rfl
    simp [magnitude]

/-- An unsigned magnitude has no redundant most-significant zero byte. -/
theorem magnitude_last_nonzero (n : ℕ) (hn : n ≠ 0) :
    (magnitude n).getLastD 0 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => contradiction
      | succ n =>
          by_cases hq : (n + 1) / 256 = 0
          · have hnlt : n + 1 < 256 := by omega
            rw [magnitude, hq]
            simp only [magnitude, List.getLastD_cons, List.getLastD_nil]
            intro hzero
            have hz := congrArg UInt8.toNat hzero
            norm_num only [UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod] at hz
            change (n + 1) % 256 = 0 at hz
            have : (n + 1) % 256 = n + 1 := Nat.mod_eq_of_lt hnlt
            omega
          · have hm : magnitude ((n + 1) / 256) ≠ [] :=
              fun h => hq ((magnitude_eq_nil_iff _).mp h)
            have hi := ih ((n + 1) / 256)
              (Nat.div_lt_self (by omega) (by omega)) hq
            rw [magnitude]
            cases he : magnitude ((n + 1) / 256) with
            | nil => exact False.elim (hm he)
            | cons b bs => simpa [he] using hi

/-- Setting the sign bit preserves the seven magnitude bits. This finite byte
lemma is reduced by the kernel, not by native execution. -/
theorem sign_bit (b : UInt8) :
    128 ≤ (b ||| 0x80).toNat ∧ (b ||| 0x80).toNat % 128 = b.toNat % 128 := by
  have h : ∀ k : Fin 256,
      128 ≤ (UInt8.ofNat k.val ||| 0x80).toNat ∧
      (UInt8.ofNat k.val ||| 0x80).toNat % 128 = k.val % 128 := by decide +kernel
  simpa using h ⟨b.toNat, b.toNat_lt_size⟩

theorem decodeNumber_append_byte (bytes : Bytes) (last : UInt8) :
    decodeNumber (bytes ++ [last]) =
      if 128 ≤ last.toNat then
        -((readLE bytes + last.toNat % 128 * 256 ^ bytes.length : ℕ) : ℤ)
      else ((readLE bytes + last.toNat % 128 * 256 ^ bytes.length : ℕ) : ℤ) := by
  simp [decodeNumber, List.reverse_append]

/-- Every integer, including negative values and values wider than an operand
limit, is recovered by the decoder. -/
theorem decodeNumber_encodeNumber (n : ℤ) : decodeNumber (encodeNumber n) = n := by
  by_cases hn : n = 0
  · subst n
    simp [encodeNumber, magnitude, decodeNumber]
  have hm : magnitude n.natAbs ≠ [] := by
    simpa [magnitude_eq_nil_iff] using hn
  obtain ⟨bytes, last, he⟩ : ∃ bytes last, magnitude n.natAbs = bytes ++ [last] := by
    exact ⟨_, _, (List.dropLast_concat_getLast hm).symm⟩
  have hr : readLE bytes + last.toNat * 256 ^ bytes.length = n.natAbs := by
    simpa [he, readLE_append_byte] using readLE_magnitude n.natAbs
  have habs : (n.natAbs : ℤ) = if n < 0 then -n else n := by
    split
    · exact Int.ofNat_natAbs_of_nonpos (by omega)
    · exact Int.natAbs_of_nonneg (by omega)
  have hempty : (magnitude n.natAbs).isEmpty = false := List.isEmpty_eq_false_iff.mpr hm
  simp only [encodeNumber, hempty, Bool.false_eq_true, ↓reduceIte]
  simp only [he, List.getLastD_concat]
  by_cases hb : 128 ≤ last.toNat
  · rw [if_pos hb]
    by_cases hneg : n < 0
    · rw [if_pos hneg, decodeNumber_append_byte]
      change -((readLE (bytes ++ [last]) + 0 * 256 ^ (bytes ++ [last]).length : ℕ) : ℤ) = n
      simp only [zero_mul, add_zero]
      rw [readLE_append_byte, hr, habs, if_pos hneg, neg_neg]
    · rw [if_neg hneg, decodeNumber_append_byte]
      change ((readLE (bytes ++ [last]) + 0 * 256 ^ (bytes ++ [last]).length : ℕ) : ℤ) = n
      simp only [zero_mul, add_zero]
      rw [readLE_append_byte, hr, habs, if_neg hneg]
  · rw [if_neg hb]
    have hmod : last.toNat % 128 = last.toNat := Nat.mod_eq_of_lt (by omega)
    by_cases hneg : n < 0
    · rw [if_pos hneg, List.dropLast_concat, decodeNumber_append_byte,
        if_pos (sign_bit last).1, (sign_bit last).2, hmod, hr, habs, if_pos hneg, neg_neg]
    · rw [if_neg hneg, decodeNumber_append_byte, if_neg hb, hmod, hr, habs, if_neg hneg]

theorem encodeNumber_injective : Function.Injective encodeNumber := by
  intro a b h
  have := congrArg decodeNumber h
  simpa only [decodeNumber_encodeNumber] using this

/-- The encoder always produces the canonical minimal signed representation. -/
theorem encodeNumber_minimal (n : ℤ) : minimallyEncoded (encodeNumber n) = true := by
  by_cases hn : n = 0
  · subst n
    simp [encodeNumber, magnitude, minimallyEncoded]
  have hm : magnitude n.natAbs ≠ [] := by
    simpa [magnitude_eq_nil_iff] using hn
  obtain ⟨bytes, last, he⟩ : ∃ bytes last, magnitude n.natAbs = bytes ++ [last] :=
    ⟨_, _, (List.dropLast_concat_getLast hm).symm⟩
  have hlast : last ≠ 0 := by
    simpa [he] using magnitude_last_nonzero n.natAbs (by simpa using hn)
  have hnat : last.toNat ≠ 0 := by
    intro hz
    exact hlast (UInt8.toNat.inj (by simpa using hz))
  have hempty : (magnitude n.natAbs).isEmpty = false := List.isEmpty_eq_false_iff.mpr hm
  simp only [encodeNumber, hempty, Bool.false_eq_true, ↓reduceIte]
  simp only [he, List.getLastD_concat]
  by_cases hb : 128 ≤ last.toNat
  · rw [if_pos hb]
    split <;> simp [minimallyEncoded, List.reverse_append, hb]
  · rw [if_neg hb]
    have hmod : last.toNat % 128 ≠ 0 := by omega
    split <;>
      simp only [List.dropLast_concat, minimallyEncoded, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.reverse_reverse, (sign_bit last).2, hmod, ↓reduceIte]

/-- The only reason a freshly encoded integer fails numeric parsing is length. -/
theorem number_encodeNumber_iff (limit : ℕ) (minimal : Bool) (n : ℤ) :
    number limit minimal (encodeNumber n) = some n ↔ (encodeNumber n).length ≤ limit := by
  simp [number_iff, encodeNumber_minimal, decodeNumber_encodeNumber]

theorem truth_encodeNumber (n : ℤ) : truth (encodeNumber n) = decide (n ≠ 0) := by
  simp [truth, decodeNumber_encodeNumber]

theorem magnitude_step (n : ℕ) (hn : n ≠ 0) :
    magnitude n = UInt8.ofNat (n % 256) :: magnitude (n / 256) := by
  cases n with
  | zero => contradiction
  | succ n => rw [magnitude]

theorem magnitude_readLE (bytes : Bytes)
    (h : bytes = [] ∨ bytes.getLastD 0 ≠ 0) : magnitude (readLE bytes) = bytes := by
  induction bytes with
  | nil => simp [readLE, magnitude]
  | cons b bs ih =>
      have hlast : (b :: bs).getLastD 0 ≠ 0 := h.resolve_left (by simp)
      have ht : bs = [] ∨ bs.getLastD 0 ≠ 0 := by
        cases bs with
        | nil => exact Or.inl rfl
        | cons d ds => exact Or.inr (by simpa using hlast)
      have he := ih ht
      have hb : b.toNat < 256 := b.toNat_lt_size
      have hn : readLE (b :: bs) ≠ 0 := by
        intro hz
        change b.toNat + 256 * readLE bs = 0 at hz
        have hzbs : readLE bs = 0 := by omega
        have hbs : bs = [] := by simpa [hzbs, magnitude] using he.symm
        subst bs
        have hbzero : b = 0 := UInt8.toNat.inj (by simpa using (show b.toNat = 0 by omega))
        simp [hbzero] at hlast
      have hmod : readLE (b :: bs) % 256 = b.toNat := by
        change (b.toNat + 256 * readLE bs) % 256 = b.toNat
        omega
      have hdiv : readLE (b :: bs) / 256 = readLE bs := by
        change (b.toNat + 256 * readLE bs) / 256 = readLE bs
        omega
      rw [magnitude_step _ hn, hmod, hdiv, he, UInt8.ofNat_toNat]

theorem readLE_append_byte_pos (bytes : Bytes) (last : UInt8) (hl : last ≠ 0) :
    0 < readLE (bytes ++ [last]) := by
  have hb : 0 < last.toNat := by
    by_contra h
    exact hl (UInt8.toNat.inj (by simpa using (show last.toNat = 0 by omega)))
  rw [readLE_append_byte]
  have hp : 0 < last.toNat * 256 ^ bytes.length := Nat.mul_pos hb (by positivity)
  omega

/-- Expose sign-bit handling independently of the unsigned radix conversion. -/
theorem encodeNumber_signed_bytes (bytes : Bytes) (last : UInt8) (hl : last ≠ 0)
    (negative : Bool) :
    encodeNumber (if negative then -(readLE (bytes ++ [last]) : ℤ)
      else (readLE (bytes ++ [last]) : ℤ)) =
    if 128 ≤ last.toNat then (bytes ++ [last]) ++ [if negative then 0x80 else 0]
    else bytes ++ [if negative then last ||| 0x80 else last] := by
  have hm := magnitude_readLE (bytes ++ [last]) (Or.inr (by simpa using hl))
  have hp := readLE_append_byte_pos bytes last hl
  have hempty : (bytes ++ [last]).isEmpty = false := by simp
  cases negative <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, encodeNumber,
      Int.natAbs_neg, Int.natAbs_natCast, hm, hempty, List.getLastD_concat]
  · have hn : ¬(readLE (bytes ++ [last]) : ℤ) < 0 := by omega
    simp only [hn, ↓reduceIte]
  · have hn : -(readLE (bytes ++ [last]) : ℤ) < 0 := by omega
    simp only [hn, ↓reduceIte, List.dropLast_concat]

theorem restore_sign_bit (last : UInt8) (h : 128 ≤ last.toNat) :
    UInt8.ofNat (last.toNat % 128) ||| 0x80 = last := by
  have table : ∀ k : Fin 256, 128 ≤ k.val →
      UInt8.ofNat (k.val % 128) ||| 0x80 = UInt8.ofNat k.val := by decide +kernel
  simpa using table ⟨last.toNat, last.toNat_lt_size⟩ h

/-- Conversely, decoding and encoding preserves every minimal byte string.
The minimality hypothesis excludes positive/negative zero and redundant padding. -/
theorem encodeNumber_decodeNumber (raw : Bytes) (h : minimallyEncoded raw = true) :
    encodeNumber (decodeNumber raw) = raw := by
  by_cases hempty : raw = []
  · subst raw
    simp [decodeNumber, encodeNumber, magnitude]
  obtain ⟨bytes, last, rfl⟩ : ∃ bytes last, raw = bytes ++ [last] :=
    ⟨_, _, (List.dropLast_concat_getLast hempty).symm⟩
  rw [decodeNumber_append_byte]
  have hb : last.toNat < 256 := last.toNat_lt_size
  by_cases hz : last.toNat % 128 = 0
  · have hr : bytes.reverse ≠ [] := by
      intro he
      simp [minimallyEncoded, List.reverse_append, hz, he] at h
    obtain ⟨pre, previous, he⟩ : ∃ pre previous, bytes = pre ++ [previous] := by
      have hn : bytes ≠ [] := by simpa using hr
      exact ⟨_, _, (List.dropLast_concat_getLast hn).symm⟩
    subst bytes
    have hprev : 128 ≤ previous.toNat := by
      simpa [minimallyEncoded, List.reverse_append, hz] using h
    have hprevne : previous ≠ 0 := by
      intro he
      simp [he] at hprev
    by_cases hsign : 128 ≤ last.toNat
    · have hlast : last = 0x80 := UInt8.toNat.inj (by change last.toNat = 128; omega)
      rw [if_pos hsign, hz]
      simp only [zero_mul, add_zero]
      rw [show encodeNumber (-(readLE (pre ++ [previous]) : ℤ)) = _ from
        encodeNumber_signed_bytes pre previous hprevne true]
      simp [hprev, hlast]
    · have hlast : last = 0 := UInt8.toNat.inj (by change last.toNat = 0; omega)
      rw [if_neg hsign, hz]
      simp only [zero_mul, add_zero]
      rw [show encodeNumber ((readLE (pre ++ [previous]) : ℤ)) = _ from
        encodeNumber_signed_bytes pre previous hprevne false]
      simp [hprev, hlast]
  · let digit := UInt8.ofNat (last.toNat % 128)
    have hd : digit.toNat = last.toNat % 128 := by
      apply UInt8.toNat_ofNat_of_lt'
      change last.toNat % 128 < 256
      have := Nat.mod_lt last.toNat (by decide : 0 < 128)
      omega
    have hdlt : digit.toNat < 128 := by rw [hd]; omega
    have hdne : digit ≠ 0 := by
      intro he
      have := congrArg UInt8.toNat he
      simp only [hd, UInt8.toNat_zero] at this
      exact hz this
    have hvalue : readLE bytes + last.toNat % 128 * 256 ^ bytes.length =
        readLE (bytes ++ [digit]) := by rw [readLE_append_byte, hd]
    rw [hvalue]
    by_cases hsign : 128 ≤ last.toNat
    · rw [if_pos hsign]
      rw [show encodeNumber (-(readLE (bytes ++ [digit]) : ℤ)) = _ from
        encodeNumber_signed_bytes bytes digit hdne true]
      simp only [not_le.mpr hdlt, ↓reduceIte, Bool.true_eq]
      rw [restore_sign_bit last hsign]
    · rw [if_neg hsign]
      rw [show encodeNumber ((readLE (bytes ++ [digit]) : ℤ)) = _ from
        encodeNumber_signed_bytes bytes digit hdne false]
      have he : digit = last := by
        dsimp [digit]
        rw [Nat.mod_eq_of_lt (by omega), UInt8.ofNat_toNat]
      simp [not_le.mpr hdlt, he, hsign]

theorem minimal_encoding_unique (a b : Bytes)
    (ha : minimallyEncoded a = true) (hb : minimallyEncoded b = true)
    (h : decodeNumber a = decodeNumber b) : a = b := by
  rw [← encodeNumber_decodeNumber a ha, ← encodeNumber_decodeNumber b hb, h]

end Dovetail.Consensus.Bitcoin.Script
