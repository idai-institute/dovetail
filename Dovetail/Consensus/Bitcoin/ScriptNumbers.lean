import Dovetail.Consensus.Bitcoin.ScriptSyntax

/-! Bitcoin signed-magnitude Script numbers. Numeric opcode input lengths are
checked separately from truth evaluation: negative zero is false, and arithmetic
may produce a longer output than a subsequent numeric opcode permits. -/
namespace Dovetail.Consensus.Bitcoin.Script

def magnitude : ℕ → Bytes
  | 0 => []
  | n + 1 => UInt8.ofNat ((n + 1) % 256) :: magnitude ((n + 1) / 256)
termination_by n => n

theorem readLE_magnitude (n : ℕ) : readLE (magnitude n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [magnitude, readLE]
      | succ n =>
          rw [magnitude]
          change (UInt8.ofNat ((n + 1) % 256)).toNat + 256 * readLE (magnitude ((n + 1) / 256)) = n + 1
          rw [ih ((n + 1) / 256) (Nat.div_lt_self (by omega) (by omega))]
          simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod]
          omega

def encodeNumber (n : ℤ) : Bytes :=
  let bytes := magnitude n.natAbs
  if bytes.isEmpty then []
  else
    let last := bytes.getLastD 0
    if 128 ≤ last.toNat then bytes ++ [if n < 0 then 0x80 else 0]
    else if n < 0 then bytes.dropLast ++ [last ||| 0x80] else bytes

def decodeNumber (bytes : Bytes) : ℤ :=
  match bytes.reverse with
  | [] => 0
  | last :: rest =>
      let value : ℤ := (readLE rest.reverse + last.toNat % 128 * 256 ^ rest.length : ℕ)
      if 128 ≤ last.toNat then -value else value

/-- Consensus truth conversion has no four-byte numeric-input limit. -/
def truth (bytes : Bytes) : Bool := decide (decodeNumber bytes ≠ 0)

def minimallyEncoded (bytes : Bytes) : Bool :=
  match bytes.reverse with
  | [] => true
  | last :: rest =>
      if last.toNat % 128 = 0 then
        match rest with
        | [] => false
        | previous :: _ => decide (128 ≤ previous.toNat)
      else true

def number (maxBytes : ℕ) (minimal : Bool) (bytes : Bytes) : Option ℤ :=
  if bytes.length ≤ maxBytes ∧ (minimal = true → minimallyEncoded bytes = true) then
    some (decodeNumber bytes) else none

theorem number_iff (limit : ℕ) (minimal : Bool) (bytes : Bytes) (n : ℤ) :
    number limit minimal bytes = some n ↔ bytes.length ≤ limit ∧
      (minimal = true → minimallyEncoded bytes = true) ∧ decodeNumber bytes = n := by
  simp only [number]
  split <;> simp_all

theorem truth_false_iff (bytes : Bytes) : truth bytes = false ↔ decodeNumber bytes = 0 := by
  simp [truth]

theorem readLE_lt (bytes : Bytes) : readLE bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons b bs ih =>
      have hb := b.toNat_lt_size
      change b.toNat + 256 * readLE bs < 256 ^ (bs.length + 1)
      rw [pow_succ]
      change b.toNat < 256 at hb
      omega

/-- A nonempty encoding reserves one bit for the sign. -/
theorem decodeNumber_magnitude_lt (bytes : Bytes) (h : bytes ≠ []) :
    (decodeNumber bytes).natAbs < 128 * 256 ^ (bytes.length - 1) := by
  have hr : bytes.reverse ≠ [] := by simpa using h
  have hl : bytes.reverse.length = bytes.length := List.length_reverse
  unfold decodeNumber
  cases he : bytes.reverse with
  | nil => exact False.elim (hr he)
  | cons last rest =>
      have hv := readLE_lt rest.reverse
      have hb := Nat.mod_lt last.toNat (by decide : 0 < 128)
      have hm := Nat.mul_le_mul_right (256 ^ rest.length)
        (show last.toNat % 128 ≤ 127 by omega)
      simp only [he, List.length_cons] at hl
      simp only [List.length_reverse] at hv
      have length_eq : bytes.length - 1 = rest.length := by omega
      rw [length_eq]
      simp only [he]
      split <;> (try simp only [Int.natAbs_neg, Int.natAbs_natCast]) <;> omega

theorem readLE_zeros (n : ℕ) : readLE (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, readLE] using ih

/-- Negative zero is false at every length, independently of numeric-input limits. -/
theorem negative_zero_false (n : ℕ) : truth (List.replicate n 0 ++ [0x80]) = false := by
  simp [truth, decodeNumber, List.reverse_append, readLE_zeros]

theorem number_bound (limit : ℕ) (minimal : Bool) (bytes : Bytes) (n : ℤ)
    (h : number limit minimal bytes = some n) : bytes.length ≤ limit := by
  unfold number at h
  split at h
  · exact (by assumption : bytes.length ≤ limit ∧ _).1
  · contradiction

theorem number_value (limit : ℕ) (minimal : Bool) (bytes : Bytes) (n : ℤ)
    (h : number limit minimal bytes = some n) : decodeNumber bytes = n := by
  unfold number at h
  split at h
  · exact Option.some.inj h
  · contradiction

/-- Four-byte arithmetic operands fit the symmetric signed-magnitude range. -/
theorem four_byte_range (minimal : Bool) (bytes : Bytes) (n : ℤ)
    (h : number 4 minimal bytes = some n) : n.natAbs ≤ 2147483647 := by
  have hv := number_value 4 minimal bytes n h
  have hl := number_bound 4 minimal bytes n h
  by_cases he : bytes = []
  · subst bytes
    have hn : n = 0 := by simpa [decodeNumber] using hv.symm
    simp [hn]
  · have hb := decodeNumber_magnitude_lt bytes he
    have hp := Nat.pow_le_pow_right (by decide : 0 < 256)
      (show bytes.length - 1 ≤ 3 by omega)
    rw [hv] at hb
    norm_num at hp
    omega

theorem negative_zero_is_false : truth [0x80] = false ∧ truth [0, 0x80] = false := by decide

theorem arithmetic_overflow_is_deferred : encodeNumber 2147483648 = [0, 0, 0, 128, 0] ∧
    number 4 false [0, 0, 0, 128, 0] = none ∧
    number 5 false [0, 0, 0, 128, 0] = some 2147483648 := by
  constructor
  · norm_num [encodeNumber, magnitude]; decide
  · decide

theorem nonminimal_is_flag_dependent : number 4 false [0] = some 0 ∧ number 4 true [0] = none := by decide

end Dovetail.Consensus.Bitcoin.Script
