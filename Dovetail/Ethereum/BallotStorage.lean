import Dovetail.Ethereum.Ballot

/-! Solidity storage encoding of the ballot registry's six occupied slots.
This representation is independent of EVM execution; the bytecode proof must
show that executing the artifact preserves it. -/

namespace Dovetail.Ethereum.Ballot

/-- Solidity encodes a canonical Boolean in one byte as zero or one. -/
def boolWord (value : Bool) : Nat := if value then 1 else 0

/-- Slot five contains the choice followed by the three one-byte signer flags. -/
def packedResult (s : State) : Nat :=
  s.choice.val + 256 * boolWord (s.signed 0) + 65536 * boolWord (s.signed 1) +
    16777216 * boolWord (s.signed 2)

/-- The raw value in each occupied storage slot; other slots are zero at creation. -/
def storage (c : Config) (s : State) : Nat → Nat
  | 0 => c.specification.val
  | 1 => (c.participants 0).val
  | 2 => (c.participants 1).val
  | 3 => (c.participants 2).val + 2 ^ 160 * c.choices
  | 4 => s.root.val
  | 5 => packedResult s
  | _ => 0

/-- Read one of the three canonical signer bytes from slot five. -/
def signerByte (packed : Nat) (i : Participant) : Nat :=
  if i = 0 then packed / 256 % 256
  else if i = 1 then packed / 65536 % 256
  else packed / 16777216 % 256

private theorem boolWord_bound (value : Bool) : boolWord value ≤ 1 := by
  cases value <;> decide

/-- The choice occupies exactly the low byte of its packed storage slot. -/
theorem packed_choice (s : State) : packedResult s % 256 = s.choice.val := by
  have bound := s.choice.isLt
  unfold packedResult
  omega

/-- Each extracted signer byte equals the corresponding canonical Boolean. -/
theorem packed_signer (s : State) (i : Participant) :
    signerByte (packedResult s) i = boolWord (s.signed i) := by
  have bound := s.choice.isLt
  have h0 := boolWord_bound (s.signed 0)
  have h1 := boolWord_bound (s.signed 1)
  have h2 := boolWord_bound (s.signed 2)
  fin_cases i <;> simp [signerByte, packedResult] <;> omega

/-- No valid packed result uses bits above its four bytes. -/
theorem packed_bound (s : State) : packedResult s < 2 ^ 32 := by
  have bound := s.choice.isLt
  have h0 := boolWord_bound (s.signed 0)
  have h1 := boolWord_bound (s.signed 1)
  have h2 := boolWord_bound (s.signed 2)
  unfold packedResult
  omega

/-- Packing the choice count preserves the third participant's low 160 address bits. -/
theorem packed_participant (c : Config) (s : State) :
    storage c s 3 % 2 ^ 160 = (c.participants 2).val := by
  have bound := (c.participants 2).isLt
  simp only [storage, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt bound

/-- The choice count is recovered exactly above the third participant's address. -/
theorem packed_choices (c : Config) (s : State) :
    storage c s 3 / 2 ^ 160 = c.choices := by
  have bound := (c.participants 2).isLt
  simp only [storage, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 160),
    Nat.div_eq_of_lt bound, Nat.zero_add]

end Dovetail.Ethereum.Ballot
