import ExpressionProof
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM dovetail_runtime ArithmeticProof ExpressionProof
namespace ArgumentsProof
open Dovetail.Protocol.RustMachine

def observeValues (v : Option (alloc.vec.Vec U64)) : Option (List Nat) :=
  v.map (fun x => x.val.map UScalar.val)

theorem loop_success (xs : List runtime.Expr) (hx : xs.length ≤ Usize.max)
    (registers : Slice U64) (values : alloc.vec.Vec U64)
    (bound : values.val.length + xs.length ≤ Usize.max) :
    ∃ r, runtime.eval_arguments_loop ⟨xs, hx⟩ registers values = ok r ∧
      observeValues r = (xs.mapM (fun e => (erase e).eval (registers.val.map UScalar.val))).map
        (values.val.map UScalar.val ++ ·) := by
  induction xs generalizing values with
  | nil =>
    unfold runtime.eval_arguments_loop
    rw [loop.eq_1]
    simp [runtime.eval_arguments_loop.body,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      rust_primitives.sequence.seq_len, UScalar.eq_equiv, observeValues]
  | cons e es ih =>
    obtain ⟨v, hv, he⟩ := eval_success e registers
    have hs : es.length ≤ Usize.max := by simp only [List.length_cons] at hx; omega
    have hn : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        (⟨e :: es, hx⟩ : Slice runtime.Expr) = ok (.Some e, ⟨es, hs⟩) := by
      simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        rust_primitives.sequence.seq_len, UScalar.eq_equiv, rust_primitives.sequence.seq_remove]
    unfold runtime.eval_arguments_loop
    rw [loop.eq_1]
    simp only [runtime.eval_arguments_loop.body, hn, bind_tc_ok]
    cases v with
    | none =>
      simp [hv, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
        observeValues, List.mapM_cons, ← he, observe]
    | some a =>
      have hp : (values.val ++ [a]).length ≤ Usize.max := by
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega
      let next : alloc.vec.Vec U64 := ⟨values.val ++ [a], hp⟩
      have hpush : alloc.vec.Vec.push values a = ok next := by
        simp [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, show values.val.length < Usize.max by simpa using hp, next]
      have hb : next.val.length + es.length ≤ Usize.max := by
        simp only [next, List.length_append, List.length_cons, List.length_nil] at *
        omega
      obtain ⟨r, hr, ho⟩ := ih hs next hb
      refine ⟨r, ?_, ?_⟩
      · simpa [runtime.eval_arguments_loop, runtime.eval_arguments_loop.body, hv, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
          bind_tc_ok, hpush] using hr
      · cases hrest : es.mapM (fun e => (erase e).eval (registers.val.map UScalar.val)) <;>
          simpa [next, List.map_append, List.append_assoc, List.mapM_cons,
            ← he, observe, hrest] using ho

theorem eval_success (expressions : Slice runtime.Expr) (registers : Slice U64) :
    ∃ r, runtime.eval_arguments expressions registers = ok r ∧
      observeValues r = expressions.val.mapM (fun e => (erase e).eval (registers.val.map UScalar.val)) := by
  obtain ⟨r, hr, ho⟩ := loop_success expressions.val expressions.property registers
    (Slice.new U64) (by simpa [Slice.new] using expressions.property)
  refine ⟨r, ?_, ?_⟩
  · simpa [runtime.eval_arguments, alloc.vec.Vec.new, rust_primitives.sequence.seq_empty,
      core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice] using hr
  · simpa [Slice.new] using ho

end ArgumentsProof
