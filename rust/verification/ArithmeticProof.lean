import DovetailRuntime.Extraction
import RustMachine

/-! The checker supplies a byte-identical copy of RustMachine.lean and freshly
extracts arithmetic.rs. This file proves the extracted native arithmetic kernel;
the expression and instruction bridges import it separately.
This bridge is checked under the pinned Aeneas Lean 4.31 toolchain. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
namespace ArithmeticProof
open Dovetail.Protocol.RustMachine

def observe : core.option.Option U64 → Option Nat
  | .None => none
  | .Some x => some x.val

def opcode : Binary → U8
  | .add => 0#uscalar | .sub => 1#uscalar | .mul => 2#uscalar | .div => 3#uscalar | .rem => 4#uscalar
  | .eq => 5#uscalar | .ne => 6#uscalar | .lt => 7#uscalar | .le => 8#uscalar | .gt => 9#uscalar
  | .ge => 10#uscalar | .and => 11#uscalar | .or => 12#uscalar

theorem add_correct (a b : U64) :
    (do let r ← dovetail_runtime.arithmetic.binary (opcode .add) a b; ok (observe r)) =
      ok (evalBinary .add a.val b.val) := by
  by_cases h : a.val + b.val < wordLimit
  all_goals simp [dovetail_runtime.arithmetic.binary, opcode, core.num.U64.checked_add,
    core.num.U64.overflowing_add, rust_primitives.arithmetic.overflowing_add_u64,
    UScalar.overflowing_add, BitVec.uaddOverflow, observe, evalBinary, checked,
    h, show (18446744073709551616 ≤ a.val + b.val) ↔ ¬ a.val + b.val < wordLimit by simp [wordLimit]]
  change (a.bv + b.bv).toNat = a.val + b.val
  exact Nat.mod_eq_of_lt h

theorem sub_correct (a b : U64) :
    (do let r ← dovetail_runtime.arithmetic.binary (opcode .sub) a b; ok (observe r)) =
      ok (evalBinary .sub a.val b.val) := by
  by_cases h : b.val ≤ a.val
  all_goals simp [dovetail_runtime.arithmetic.binary, opcode, core.num.U64.checked_sub,
    core.num.U64.overflowing_sub, rust_primitives.arithmetic.overflowing_sub_u64,
    uoverflowing_sub, observe, evalBinary, h, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  change (a.bv - b.bv).toNat = a.val - b.val
  exact BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using h)

theorem mul_correct (a b : U64) :
    (do let r ← dovetail_runtime.arithmetic.binary (opcode .mul) a b; ok (observe r)) =
      ok (evalBinary .mul a.val b.val) := by
  by_cases h : a.val * b.val < wordLimit
  all_goals simp [dovetail_runtime.arithmetic.binary, opcode, core.num.U64.checked_mul,
    core.num.U64.overflowing_mul, rust_primitives.arithmetic.overflowing_mul_u64,
    uoverflowing_mul, observe, evalBinary, checked, h,
    show (18446744073709551616 ≤ a.val * b.val) ↔ ¬ a.val * b.val < wordLimit by simp [wordLimit]]
  change (a.bv * b.bv).toNat = a.val * b.val
  exact Nat.mod_eq_of_lt h

theorem div_correct (a b : U64) :
    (do let r ← dovetail_runtime.arithmetic.binary (opcode .div) a b; ok (observe r)) =
      ok (evalBinary .div a.val b.val) := by
  by_cases h : b.val = 0
  · simp [dovetail_runtime.arithmetic.binary, opcode, core.num.U64.checked_div,
      UScalar.eq_equiv, h, observe, evalBinary]
  · obtain ⟨v, hv, he⟩ := UScalar.div_spec a h
    simp [dovetail_runtime.arithmetic.binary, opcode, core.num.U64.checked_div,
      h, hv, observe, evalBinary, he]

theorem rem_correct (a b : U64) :
    (do let r ← dovetail_runtime.arithmetic.binary (opcode .rem) a b; ok (observe r)) =
      ok (evalBinary .rem a.val b.val) := by
  by_cases h : b.val = 0
  · simp [dovetail_runtime.arithmetic.binary, opcode, core.num.U64.checked_rem,
      UScalar.eq_equiv, h, observe, evalBinary]
  · simp [dovetail_runtime.arithmetic.binary, opcode, core.num.U64.checked_rem,
      h, HMod.hMod, UScalar.rem, observe, evalBinary]
    exact BitVec.toNat_umod

theorem binary_correct (op : Binary) (a b : U64) :
    (do let r ← dovetail_runtime.arithmetic.binary (opcode op) a b; ok (observe r)) =
      ok (evalBinary op a.val b.val) := by
  cases op with
  | add => exact add_correct a b
  | sub => exact sub_correct a b
  | mul => exact mul_correct a b
  | div => exact div_correct a b
  | rem => exact rem_correct a b
  | _ => simp [Aeneas.Std.lift, Bool.toNat, bne, dovetail_runtime.arithmetic.binary, opcode, observe, evalBinary,
      UScalar.eq_equiv, UScalar.lt_equiv, UScalar.le_equiv]
         <;> split <;> simp_all [UScalar.eq_equiv]
end ArithmeticProof
