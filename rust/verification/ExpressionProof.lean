import ArithmeticProof

/-! Correspondence and termination in the extracted Rust semantics for every
finite expression and bounded register slice. Native code generation, JSON decoding,
stack/allocation limits and the enclosing state machine are separate obligations. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM dovetail_runtime ArithmeticProof
namespace ExpressionProof
open Dovetail.Protocol.RustMachine

def eraseOp : runtime.Binary → Binary
  | .Add => .add | .Sub => .sub | .Mul => .mul | .Div => .div | .Rem => .rem
  | .Eq => .eq | .Ne => .ne | .Lt => .lt | .Le => .le | .Gt => .gt | .Ge => .ge
  | .And => .and | .Or => .or

def erase : runtime.Expr → Expr
  | .Constant n => .constant n.val
  | .Register i => .register i.val
  | .Binary op l r => .binary (eraseOp op) (erase l) (erase r)

theorem success {x : RustM (core.option.Option U64)} {value : Option Nat}
    (h : (do let r ← x; ok (observe r)) = ok value) :
    ∃ r, x = ok r ∧ observe r = value := by
  cases x with
  | ok r => exact ⟨r, rfl, RustM.ok.inj h⟩
  | fail _ => simp at h
  | div => simp at h

@[simp] theorem checked_value (v : U64) : checked v.val = some v.val :=
  if_pos v.hBounds

@[simp] theorem code_eq (op : runtime.Binary) :
    runtime.Binary.code op = ok (opcode (eraseOp op)) := by cases op <;> rfl

@[simp] theorem eq_and (op : runtime.Binary) :
    runtime.Binary.Insts.CoreCmpPartialEqBinary.eq op .And =
      ok (decide (eraseOp op = .and)) := by cases op <;> rfl

@[simp] theorem eq_or (op : runtime.Binary) :
    runtime.Binary.Insts.CoreCmpPartialEqBinary.eq op .Or =
      ok (decide (eraseOp op = .or)) := by cases op <;> rfl

theorem eval_success (e : runtime.Expr) (registers : Slice U64) :
    ∃ r, runtime.Expr.eval e registers = ok r ∧
      observe r = (erase e).eval (registers.val.map UScalar.val) := by
  induction e with
  | Constant value =>
    refine ⟨.Some value, ?_, ?_⟩
    · rw [runtime.Expr.eval]
    · simp [observe, erase, Expr.eval, checked, show value.val < wordLimit from value.hBounds]
  | Register index =>
    simp [runtime.Expr.eval, core.slice.Slice.get,
      core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
      Slice.index_usize, UScalar.lt_equiv, erase, Expr.eval]
    by_cases h : index.val < registers.val.length <;> simp [h, observe]
  | Binary op l r ihl ihr =>
    obtain ⟨lo, hl, hls⟩ := ihl
    obtain ⟨ro, hr, hrs⟩ := ihr
    simp only [erase, Expr.eval, ← hls, ← hrs]
    clear hls hrs
    rw [runtime.Expr.eval]
    simp only [hl, hr, bind_tc_ok, eq_and, eq_or, code_eq]
    cases lo with
    | none =>
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
        observe]
    | some a =>
      cases ro with
      | none =>
        by_cases ha : a.val = 0 <;> cases op <;>
          simp_all [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
            eraseOp, observe, UScalar.eq_equiv]
      | some b =>
        obtain ⟨out, hout, hobs⟩ := success (binary_correct (eraseOp op) a b)
        by_cases ha : a.val = 0 <;> cases op <;>
          simp_all [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
            eraseOp, observe, UScalar.eq_equiv]
theorem eval_correct (e : runtime.Expr) (registers : Slice U64) :
    (do let r ← runtime.Expr.eval e registers; ok (observe r)) =
      ok ((erase e).eval (registers.val.map UScalar.val)) := by
  obtain ⟨r, hr, he⟩ := eval_success e registers
  simp [hr, he]

end ExpressionProof
