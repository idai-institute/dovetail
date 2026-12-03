import ArgumentsProof
import Mathlib.Tactic.IntervalCases
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM dovetail_runtime ArithmeticProof ExpressionProof ArgumentsProof
namespace RuntimeProof
open Dovetail.Protocol.RustMachine

def eraseRequest (r : runtime.Request) : Option Request := do
  let effect ← decodeEffect r.effect.val
  return ⟨effect, r.arguments.val.map UScalar.val⟩

def eraseStatus : runtime.Status → Option Status
  | .Running => some .running
  | .Waiting r d n => (eraseRequest r).map (Status.waiting · d.val n.val)
  | .Returned v => some (.returned v.val)
  | .Fault c => some (.fault c.val)
  | .Cancelled => some .cancelled

def eraseState (s : runtime.State) : Option State :=
  (eraseStatus s.status).map (fun status => ⟨s.pc.val, s.registers.val.map UScalar.val, status, s.cancel_requested⟩)

def eraseInput : runtime.Input → Input
  | .Tick => .tick | .Reply v => .reply v.val | .Failure c => .failure c.val | .Cancel => .cancel

def eraseInstruction (i : runtime.Instruction) : ObjectInstruction :=
  ⟨i.opcode.val, i.dst.val, i.args.val.map erase, i.yes.val, i.no.val⟩

theorem store_success (s : runtime.State) (dst : Usize) (value : U64) (next : Usize)
    (m : State) (hs : eraseState s = some m) :
    ∃ r, runtime.store s dst value next = ok r ∧
      eraseState r = some (store m dst.val value.val next.val) := by
  obtain ⟨status, hstatus, rfl⟩ := Option.map_eq_some_iff.mp hs
  simp only [runtime.store, alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut,
    alloc.vec.Vec.as_mut_slice, rust_primitives.sequence.seq_to_slice_mut,
    core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length, bind_tc_ok, UScalar.lt_equiv, Slice.len_val]
  by_cases h : dst.val < s.registers.val.length
  · simp [h, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize,
      Slice.index_usize, eraseState, eraseStatus, store, value.hBounds,
      show value.val < wordLimit from value.hBounds, Slice.set, Slice.setAtNat]
  · simp [h, runtime.fault, eraseState, eraseStatus, store]

@[simp] theorem slice_get {T : Type} (s : Slice T) (i : Usize) :
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i =
      ok s.val[i.val]? := by
  simp [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
    Slice.index_usize, UScalar.lt_equiv]
  by_cases h : i.val < s.val.length <;> simp [h]

@[simp] theorem first_operand (s : Slice U64) :
    runtime.first_operand s = ok (s.val.headD 0#u64) := by
  simp only [runtime.first_operand, slice_get, bind_tc_ok]
  cases hs : s.val <;> simp [hs]

@[simp] theorem deref {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v = (ok v : RustM (Slice T)) := by rfl

@[simp] theorem vec_len {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.len v = ok (Slice.len v) := by rfl

@[simp] theorem vec_empty {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
  simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.len, rust_primitives.sequence.seq_len,
    UScalar.eq_equiv]

theorem decode_bound (i : ObjectInstruction) (m : Instruction) (hm : decode i = some m) :
    i.opcode ≤ 14 := by
  unfold decode at hm
  split at hm <;> try omega
  simp only [decodeEffect] at hm
  split at hm <;> simp_all


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem tick_effect (code : Slice runtime.Instruction) (s : runtime.State)
    (hs : s.status = .Running) (i : runtime.Instruction) (hi : code.val[s.pc.val]? = some i)
    (hg : 4 ≤ i.opcode.val) (m : Instruction) (hm : decode (eraseInstruction i) = some m) :
    ∃ r, runtime.step code s .Tick = ok r ∧
      eraseState r = some (execute m ⟨s.pc.val, s.registers.val.map UScalar.val, .running, s.cancel_requested⟩) := by
  obtain ⟨values, hvalues, hobs⟩ := ArgumentsProof.eval_success i.args s.registers
  have hb := decode_bound (eraseInstruction i) m hm
  rcases i with ⟨⟨⟨⟨n, hn⟩⟩⟩, dst, args, yes, no⟩
  change n ≤ 14 at hb
  change 4 ≤ n at hg
  interval_cases n <;>
    simp only [decode, eraseInstruction, UScalar.val, BitVec.toNat, decodeEffect] at hm
  all_goals rw [runtime.step]; simp only [hs, slice_get, hi, bind_tc_ok]
  all_goals simp only [deref, hvalues, UScalar.le_equiv, UScalar.ofNat, UScalar.ofNatCore,
    UScalar.val, BitVec.toNat, BitVec.ofNat, Fin.ofNat]
  all_goals simp
  all_goals simp only [bind_tc_ok, hvalues]
  all_goals try simp only [Bind.bind, Pure.pure, Option.bind, Option.some.injEq] at hm
  all_goals try subst m
  case «4» | «5» | «6» | «7» | «8» | «9» | «10» | «11» | «12» | «13» | «14» =>
    cases hc : s.cancel_requested <;> cases hv : values <;>
      simp [hc, hv, runtime.fault, eraseState, eraseStatus, eraseRequest, decodeEffect,
        execute, Effect.arity, List.mapM_map, ← hobs, observeValues, hs, runtime.arity,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.Usize.Insts.CoreCmpPartialEqUsize, UScalar.eq_equiv]
    all_goals simp only [UScalar.val, UScalar.ofNat, UScalar.ofNatCore,
      BitVec.toNat, BitVec.ofNat, Fin.ofNat]
    all_goals simp [hv, observeValues] at hobs
    all_goals simp only [Function.comp_def, ← hobs, Fin.Internal.ofNat]
    all_goals (try split) <;> simp_all
    all_goals rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem tick_local (code : Slice runtime.Instruction) (s : runtime.State)
    (hs : s.status = .Running) (i : runtime.Instruction) (hi : code.val[s.pc.val]? = some i)
    (hg : i.opcode.val < 4) (m : Instruction) (hm : decode (eraseInstruction i) = some m) :
    ∃ r, runtime.step code s .Tick = ok r ∧
      eraseState r = some (execute m ⟨s.pc.val, s.registers.val.map UScalar.val, .running, s.cancel_requested⟩) := by
  obtain ⟨values, hvalues, hobs⟩ := ArgumentsProof.eval_success i.args s.registers
  have hb := decode_bound (eraseInstruction i) m hm
  rcases i with ⟨⟨⟨⟨n, hn⟩⟩⟩, dst, args, yes, no⟩
  change n ≤ 14 at hb
  change n < 4 at hg
  interval_cases n <;>
    simp only [decode, eraseInstruction, UScalar.val, BitVec.toNat, decodeEffect] at hm
  all_goals rw [runtime.step]; simp only [hs, slice_get, hi, bind_tc_ok]
  all_goals simp only [deref, hvalues, UScalar.le_equiv, UScalar.ofNat, UScalar.ofNatCore,
    UScalar.val, BitVec.toNat, BitVec.ofNat, Fin.ofNat]
  all_goals simp
  all_goals simp only [bind_tc_ok, hvalues]
  all_goals try simp only [Bind.bind, Pure.pure, Option.bind, Option.some.injEq] at hm
  all_goals try subst m
  case «0» | «1» | «3» =>
    split at hm <;> try simp only [Bind.bind, Pure.pure, Option.bind, Option.some.injEq] at hm
    all_goals try contradiction
    all_goals subst m
    rename_i e _ ha
    have he : (args.val.map erase).mapM (Expr.eval (s.registers.val.map UScalar.val)) =
        observeValues values := by simpa [List.mapM_map, Function.comp_def] using hobs.symm
    rw [ha] at he
    cases hv : values with
    | none =>
      cases heval : e.eval (s.registers.val.map UScalar.val) <;>
        simp [hv, observeValues, heval, Bind.bind, Pure.pure, Option.bind] at he
      simp [hv, runtime.fault, eraseState, eraseStatus, execute, heval]
      rfl
    | some vs =>
      cases heval : e.eval (s.registers.val.map UScalar.val) with
      | none => simp [hv, observeValues, heval, Bind.bind, Pure.pure, Option.bind] at he
      | some v =>
        have hvec : vs.val.map UScalar.val = [v] := by
          simpa [hv, observeValues, heval, Bind.bind, Pure.pure, Option.bind] using he.symm
        obtain ⟨a, hva, hav⟩ := List.map_eq_singleton_iff.mp hvec
        subst v
        simp [hv, hva, execute, heval, UScalar.eq_equiv]
        simp only [UScalar.val, UScalar.ofNat, UScalar.ofNatCore, BitVec.toNat,
          BitVec.ofNat, Fin.ofNat, Fin.Internal.ofNat]
        simp only [↓reduceIte]
        first
        | exact store_success s dst a yes _ (by simp [eraseState, eraseStatus, hs])
        | by_cases hz : a.val = 0 <;> simp_all [eraseState, eraseStatus]
  case «2» =>
    split at hm <;> try simp only [Bind.bind, Pure.pure, Option.bind, Option.some.injEq] at hm
    all_goals try contradiction
    all_goals subst m
    rename_i _ ha
    have he : (args.val.map erase).mapM (Expr.eval (s.registers.val.map UScalar.val)) =
        observeValues values := by simpa [List.mapM_map, Function.comp_def] using hobs.symm
    rw [ha] at he
    cases hv : values <;> simp [hv, observeValues, Bind.bind, Pure.pure, Option.bind] at he
    simp [hv, he, eraseState, eraseStatus, execute]

theorem decoded_fetch (xs : List runtime.Instruction) (ys : List Instruction)
    (h : decodeProgram (xs.map eraseInstruction) = some ys) (n : Nat) :
    match xs[n]?, ys[n]? with
    | none, none => True
    | some i, some m => decode (eraseInstruction i) = some m
    | _, _ => False := by
  induction xs generalizing ys n with
  | nil =>
    have hy : ys = [] := by simpa [decodeProgram] using h.symm
    subst ys
    simp
  | cons x xs ih =>
    cases hx : decode (eraseInstruction x) with
    | none => simp [decodeProgram, hx] at h
    | some m =>
      cases ht : decodeProgram (xs.map eraseInstruction) with
      | none => simp [decodeProgram, hx, show (xs.map eraseInstruction).mapM decode = none from ht] at h
      | some ms =>
        have hy : m :: ms = ys := by
          simpa [decodeProgram, hx, show (xs.map eraseInstruction).mapM decode = some ms from ht] using h
        subst ys
        cases n with
        | zero => simpa using hx
        | succ n => exact ih ms ht n

theorem step_success (code : Slice runtime.Instruction) (s : runtime.State) (input : runtime.Input)
    (modelCode : List Instruction) (m : State)
    (hcode : decodeProgram (code.val.map eraseInstruction) = some modelCode)
    (hs : eraseState s = some m) :
    ∃ r, runtime.step code s input = ok r ∧
      eraseState r = some (step modelCode m (eraseInput input)) := by
  have hs0 := hs
  obtain ⟨status, hstatus, rfl⟩ := Option.map_eq_some_iff.mp hs
  cases h : s.status with
  | Running =>
    have hst : status = .running := by simpa [h, eraseStatus] using hstatus.symm
    subst status
    cases input with
    | Tick =>
      have hf := decoded_fetch code.val modelCode hcode s.pc.val
      cases hi : code.val[s.pc.val]? with
      | none =>
        cases hm : modelCode[s.pc.val]? <;> simp [hi, hm] at hf
        simp [runtime.step, h, hi, runtime.fault, step, eraseInput, hm, eraseState, eraseStatus]
      | some i =>
        cases hm : modelCode[s.pc.val]? with
        | none => simp [hi, hm] at hf
        | some mi =>
          have hd : decode (eraseInstruction i) = some mi := by simpa [hi, hm] using hf
          simp only [eraseInput, step, hm]
          by_cases hg : i.opcode.val < 4
          · exact tick_local code s h i hi hg mi hd
          · exact tick_effect code s h i hi (by omega) mi hd
    | _ => simp [runtime.step, h, runtime.fault, step, eraseInput, eraseState, eraseStatus]
  | Waiting request dst next =>
    obtain ⟨r, hr, hst⟩ := Option.map_eq_some_iff.mp (show
      (eraseRequest request).map (Status.waiting · dst.val next.val) = some status by
      simpa [h, eraseStatus] using hstatus)
    subst status
    cases input with
    | Reply value =>
      simpa only [runtime.step, h, eraseInput, step] using store_success s dst value next _ hs0
    | _ => simp [runtime.step, h, runtime.fault, step, eraseInput, eraseState, eraseStatus, hr]
  | Returned value =>
    have hst : status = .returned value.val := by simpa [h, eraseStatus] using hstatus.symm
    subst status
    simp [runtime.step, h, step, eraseState, eraseStatus]
  | Fault value =>
    have hst : status = .fault value.val := by simpa [h, eraseStatus] using hstatus.symm
    subst status
    simp [runtime.step, h, step, eraseState, eraseStatus]
  | Cancelled =>
    have hst : status = .cancelled := by simpa [h, eraseStatus] using hstatus.symm
    subst status
    simp [runtime.step, h, step, eraseState, eraseStatus]

-- keep: Repeated interpreter calls; the task scheduler remains a separate obligation.
def runNative (code : Slice runtime.Instruction) : runtime.State → List runtime.Input → RustM runtime.State
  | s, [] => ok s
  | s, input :: rest => do
    let next ← runtime.step code s input
    runNative code next rest

theorem run_success (code : Slice runtime.Instruction) (s : runtime.State)
    (inputs : List runtime.Input) (modelCode : List Instruction) (m : State)
    (hcode : decodeProgram (code.val.map eraseInstruction) = some modelCode)
    (hs : eraseState s = some m) :
    ∃ r, runNative code s inputs = ok r ∧
      eraseState r = some (run modelCode m (inputs.map eraseInput)) := by
  induction inputs generalizing s m with
  | nil => exact ⟨s, rfl, hs⟩
  | cons input rest ih =>
    obtain ⟨next, hn, hm⟩ := step_success code s input modelCode m hcode hs
    obtain ⟨r, hr, ho⟩ := ih next _ hm
    exact ⟨r, by simpa [runNative, hn] using hr, ho⟩

theorem run_correct (code : Slice runtime.Instruction) (s : runtime.State)
    (inputs : List runtime.Input) (modelCode : List Instruction) (m : State)
    (hcode : decodeProgram (code.val.map eraseInstruction) = some modelCode)
    (hs : eraseState s = some m) :
    (do let r ← runNative code s inputs; ok (eraseState r)) =
      ok (some (run modelCode m (inputs.map eraseInput))) := by
  obtain ⟨r, hr, ho⟩ := run_success code s inputs modelCode m hcode hs
  simp [hr, ho]

end RuntimeProof
