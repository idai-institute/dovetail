import Dovetail.Consensus.Bitcoin.ScriptVerify

/-! Fuel-independent execution semantics for the concrete Script evaluator.
The small-step relation uses actual instruction decoding and execution. -/
namespace Dovetail.Consensus.Bitcoin.Script

inductive Evaluation (c : Context) (script : Bytes) : Bytes → Machine → Machine → Prop
  | done (s : Machine) (closed : s.conditions = []) : Evaluation c script [] s s
  | cons (bytes rest : Bytes) (op : Instruction) (s next final : Machine)
      (decoded : getOp bytes = some (op,rest))
      (executed : step c script rest op s = some next)
      (tail : Evaluation c script rest next final) : Evaluation c script bytes s final

theorem runFuel_sound (c : Context) (script : Bytes) (fuel : ℕ) (bytes : Bytes) (s final : Machine)
    (h : runFuel c script fuel bytes s = some final) : Evaluation c script bytes s final := by
  induction fuel generalizing bytes s final with
  | zero =>
      cases bytes with
      | nil =>
          simp only [runFuel] at h
          split at h
          · cases h; exact .done s (by simpa using (by assumption : s.conditions.isEmpty = true))
          · contradiction
      | cons b bs => simp [runFuel] at h
  | succ fuel ih =>
      cases bytes with
      | nil =>
          simp only [runFuel] at h
          split at h
          · cases h; exact .done s (by simpa using (by assumption : s.conditions.isEmpty = true))
          · contradiction
      | cons b bs =>
          simp only [runFuel] at h
          cases hd : getOp (b :: bs) with
          | none => simp [hd] at h
          | some pair =>
              rcases pair with ⟨op,rest⟩
              cases hs : step c script rest op s with
              | none => simp [hd,hs] at h
              | some next =>
                  exact .cons _ _ op s next final hd hs (ih rest next final (by simpa [hd,hs] using h))

theorem Evaluation.complete {c : Context} {script bytes : Bytes} {s final : Machine}
    (h : Evaluation c script bytes s final) (fuel : ℕ) (bound : bytes.length ≤ fuel) :
    runFuel c script fuel bytes s = some final := by
  induction h generalizing fuel with
  | done s closed => simp [runFuel, closed]
  | cons bytes rest op s next final decoded executed tail ih =>
      have progress := getOp_progress bytes op rest decoded
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases bytes with
          | nil => simp [getOp] at decoded
          | cons b bs =>
              simp only [List.length_cons] at bound progress
              simpa [runFuel,decoded,executed] using ih fuel (by omega)

theorem runFuel_iff (c : Context) (script : Bytes) (fuel : ℕ) (bytes : Bytes) (s final : Machine)
    (bound : bytes.length ≤ fuel) :
    runFuel c script fuel bytes s = some final ↔ Evaluation c script bytes s final :=
  ⟨runFuel_sound c script fuel bytes s final, fun h => h.complete fuel bound⟩

theorem Evaluation.stack_bound {c : Context} {script bytes : Bytes} {s final : Machine}
    (h : Evaluation c script bytes s final) (initial : s.stack.length + s.alt.length ≤ 1000) :
    final.stack.length + final.alt.length ≤ 1000 := by
  induction h with
  | done => exact initial
  | cons bytes rest op s next final decoded executed tail ih =>
      exact ih (step_stack_bound c script rest op s next executed)

theorem evaluate_return (c : Context) (tail : Bytes) (stack : List Bytes) (budget : ℕ) :
    evaluate {c with version := .base} (0x6a :: tail) stack budget = none := by
  simp [evaluate, runFuel, getOp, step, executeOp, active, disabledOpcode, stackBound]

theorem verify_return (c : Context) (scriptSig tail : Bytes) (witness : List Bytes) :
    verify c scriptSig (0x6a :: tail) witness = false := by
  unfold verify
  cases h : evaluate {c with version := .base} scriptSig [] <;> simp [h, evaluate_return]

theorem evaluate_long (c : Context) (script : Bytes) (stack : List Bytes) (budget : ℕ)
    (long : 10000 < script.length) : evaluate {c with version := .base} script stack budget = none := by
  have distinct : (Version.base != Version.tapscript) = true := by decide
  simp [evaluate, long, distinct]

theorem verify_long (c : Context) (scriptSig script : Bytes) (witness : List Bytes)
    (long : 10000 < script.length) : verify c scriptSig script witness = false := by
  unfold verify
  cases h : evaluate {c with version := .base} scriptSig [] <;> simp [h, evaluate_long c script _ _ long]

/-- Core's syntactic pruning rule is semantically sound for this concrete
verifier, independently of signatures, hash hardness, or a spending strategy. -/
theorem verify_unspendable (c : Context) (scriptSig : Bytes) (output : Output) (witness : List Bytes)
    (h : unspendable output = true) : verify c scriptSig output.script witness = false := by
  simp only [unspendable, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with head | long
  · cases hs : output.script with
    | nil => simp [hs] at head
    | cons op tail =>
        simp only [hs, List.head?_cons, Option.some.injEq] at head
        subst op
        simpa [hs] using verify_return c scriptSig tail witness
  · exact verify_long c scriptSig output.script witness long

/-- At the recognized tapscript key type, a successful nonempty CHECKSIG
really checks the transaction signature and consumes exactly 50 budget units.
Future key types are deliberately excluded from this authorization predicate. -/
theorem tapscript_signature_checked (c : Context) (script : Bytes) (s next : Machine)
    (sig key : Bytes) (valid : Bool) (nonempty : sig.isEmpty = false) (keySize : key.length = 32)
    (h : checkSig {c with version := .tapscript} script s sig key = some (valid, next)) :
    valid = true ∧ schnorrCheck {c with version := .tapscript} s sig key = true ∧
      next.budget + 50 = s.budget := by
  have tag : (Version.tapscript == Version.tapscript) = true := by decide
  have keyNonempty : key.isEmpty = false := by cases key <;> simp_all
  by_cases budget : 50 ≤ s.budget
  · by_cases checked : schnorrCheck {c with version := .tapscript} s sig key = true
    · simp [checkSig, tag, nonempty, keySize, keyNonempty, budget, checked] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, checked, by dsimp; omega⟩
    · simp [checkSig, tag, nonempty, keySize, keyNonempty, budget, checked] at h
  · simp [checkSig, tag, nonempty, keySize, keyNonempty, budget] at h

end Dovetail.Consensus.Bitcoin.Script
