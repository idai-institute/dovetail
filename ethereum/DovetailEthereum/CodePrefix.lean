import Blanc.Lift.Exact

/-! Lift certificates remain valid when constructor arguments extend their bytecode. -/

namespace DovetailEthereum

open Jaune Blanc.Lift

/-- The extension preserves every byte in the original code. -/
def CodePrefix (source target : ByteArray) : Prop :=
  source.data.toList <+: target.data.toList

private theorem prefix_byte {source target : ByteArray} (extension : CodePrefix source target)
    {pc : Nat} {value : UInt8} (read : byteAt source pc = some value) :
    byteAt target pc = some value := by
  obtain ⟨suffix, same⟩ := extension
  unfold byteAt at *
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
  rw [← same, List.getElem?_append_left bound]
  exact read

private theorem prefix_bytes {source target : ByteArray} (extension : CodePrefix source target)
    {pc : Nat} {bytes : Bytes} (read : bytesAt source pc bytes = true) :
    bytesAt target pc bytes = true := by
  obtain ⟨suffix, same⟩ := extension
  simp only [bytesAt, decide_eq_true_eq] at *
  rw [← same, List.drop_append]
  have bound : bytes.length ≤ (source.data.toList.drop pc).length := by
    have lengths := congrArg List.length read
    simp only [List.length_take] at lengths
    omega
  rw [List.take_append_of_le_length bound]
  exact read

/-- A structured instruction tree never relies on falling off the code buffer. -/
def noUndefined : SFunc → Bool
  | .next _ f | .dest f | .branchTo f _ | .callNext _ f | .pcAt _ f => noUndefined f
  | .branch f g => noUndefined f && noUndefined g
  | .last _ | .jump _ | .ret => true
  | .undefined => false

/-- Appending bytes preserves a checked tree with no undefined-instruction leaf. -/
theorem checkNode_prefix {source target : ByteArray} (extension : CodePrefix source target)
    (es : List Entry) (m pc : Nat) (frame : List AVal) (tree : SFunc)
    (defined : noUndefined tree = true)
    (checked : checkNode source es m pc frame tree = true) :
    checkNode target es m pc frame tree = true := by
  fun_induction checkNode source es m pc frame tree <;>
    simp_all only [checkNode, noUndefined, Bool.and_eq_true, Bool.or_eq_true,
      Bool.false_eq_true, beq_iff_eq]
  all_goals aesop (add safe [prefix_byte, prefix_bytes])

/-- An entire certificate survives appending ABI data when every tree is defined. -/
theorem cert_check_prefix {source target : ByteArray} (extension : CodePrefix source target)
    (certificate : Cert)
    (defined : certificate.all (fun entry => noUndefined entry.2) = true)
    (checked : Cert.check source certificate = true) :
    Cert.check target certificate = true := by
  simp only [Cert.check, Bool.and_eq_true] at checked ⊢
  refine ⟨checked.1, ?_⟩
  apply List.all_eq_true.mpr
  intro entry member
  exact checkNode_prefix extension _ _ _ _ _
    (List.all_eq_true.mp defined entry member)
    (List.all_eq_true.mp checked.2 entry member)

private theorem prefix_size {source target : ByteArray} (extension : CodePrefix source target) :
    source.size ≤ target.size := by
  simpa only [Array.length_toList, ByteArray.size_data] using extension.length_le

private theorem prefix_get {source target : ByteArray} (extension : CodePrefix source target)
    {pc : Nat} (bound : pc < source.size) :
    source[pc] = target[pc]'(Nat.lt_of_lt_of_le bound (prefix_size extension)) := by
  exact extension.getElem bound

private theorem prefix_noPush {source target : ByteArray} (extension : CodePrefix source target)
    (pc : Nat) (bound : pc ≤ source.size) (width : Nat) :
    noPushBefore source pc width = noPushBefore target pc width := by
  induction pc using Nat.strong_induction_on generalizing width with
  | h pc ih =>
    cases pc with
    | zero => rfl
    | succ pc =>
      cases width with
      | zero => rfl
      | succ width =>
        have original : pc < source.size := by omega
        have extended : pc < target.size := Nat.lt_of_lt_of_le original (prefix_size extension)
        simp only [noPushBefore, original, extended, dite_true, prefix_get extension original,
          ih pc (by omega) (by omega)]

/-- A valid jump into the original extension remains valid after arguments are appended. -/
theorem jumpdest_prefix {source target : ByteArray} (extension : CodePrefix source target)
    (pc : Nat) (checked : jumpdestOk source pc = true) : jumpdestOk target pc = true := by
  rw [← jumpable_eq_jumpdestOk] at checked ⊢
  unfold jumpable at checked ⊢
  split at checked
  · rename_i bound
    have extended := Nat.lt_of_lt_of_le bound (prefix_size extension)
    rw [dite_eq_left extended, ← prefix_get extension bound]
    rw [← prefix_noPush extension pc (by omega) 32]
    exact checked
  · contradiction

/-- A tree's checked jump destinations remain valid after code extension. -/
theorem jumpsOkNode_prefix {source target : ByteArray} (extension : CodePrefix source target)
    (es : List Entry) (tree : SFunc) (frame : List AVal)
    (checked : jumpsOkNode source es tree frame = true) :
    jumpsOkNode target es tree frame = true := by
  fun_induction jumpsOkNode source es tree frame <;>
    simp_all [jumpsOkNode, jumpdest_prefix extension, -List.findIdx?_eq_none_iff]
  all_goals aesop (add safe [jumpdest_prefix])

/-- Every checked jump in a certificate remains valid after code extension. -/
theorem cert_jumps_prefix {source target : ByteArray} (extension : CodePrefix source target)
    (certificate : Cert) (checked : Cert.jumpsOk source certificate = true) :
    Cert.jumpsOk target certificate = true := by
  apply List.all_eq_true.mpr
  intro entry member
  exact jumpsOkNode_prefix extension _ _ _ (List.all_eq_true.mp checked entry member)

end DovetailEthereum
