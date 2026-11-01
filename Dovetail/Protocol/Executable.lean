import Dovetail.Protocol.Language
import Dovetail.Resources
import Mathlib.Probability.Distributions.Uniform

/-! An executable fragment: finite bit-tape code, finite oracle tables, explicit
random bits, and a fuel cutoff which is reported in the returned configuration.
No arbitrary Lean callback or PMF is admitted as executable code. The semantics
is the existing costed machine, and lowering targets the protocol DSL. -/
namespace Dovetail.Protocol.Executable
open Resources

abbrev Table := List (ℕ × Bits × Bits)

def lookup (table : Table) (port : ℕ) (query : Bits) : Bits :=
  match table with
  | [] => []
  | (p, q, r) :: rest => if port = p ∧ query = q then r else lookup rest port query

def replyBound (table : Table) : ℕ :=
  table.foldr (fun row acc => max row.2.2.length acc) 1

theorem lookup_bound (table : Table) (port : ℕ) (query : Bits) :
    (lookup table port query).length ≤ replyBound table := by
  induction table with
  | nil => simp [lookup, replyBound]
  | cons row rest ih =>
    rcases row with ⟨p, q, r⟩
    simp only [lookup, replyBound, List.foldr_cons]
    split
    · exact Nat.le_max_left _ _
    · exact ih.trans (Nat.le_max_right _ _)

theorem replyBound_positive (table : Table) : 1 ≤ replyBound table := by
  induction table with
  | nil => rfl
  | cons row rest ih => exact ih.trans (Nat.le_max_right _ _)

/-- Port zero is a fresh fair bit. Other ports are finite deterministic tables. -/
def nativeStep (code : Resources.Program) (table : Table) (c : Config) (bit : Fin 2) : Config :=
  match code[c.pc]? with
  | some (.query port _) =>
    transition code c (if port = 0 then [bit = 1] else lookup table port c.queryTape.serialize)
  | _ => transition code c []

/-- This function compiles to native code. A bit is consumed per fuel step;
unused bits do not change behavior. Short tapes are padded with zero. -/
def runTape (code : Resources.Program) (table : Table) : ℕ → Config → List (Fin 2) → Config
  | 0, c, _ => c
  | fuel + 1, c, bits => runTape code table fuel (nativeStep code table c (bits.headD 0)) bits.tail

noncomputable def coin : PMF (Fin 2) := PMF.uniformOfFintype (Fin 2)
noncomputable def oracle (table : Table) : Oracle := fun port query =>
  if port = 0 then coin.map (fun bit => [bit = 1]) else PMF.pure (lookup table port query)

noncomputable def tapes : ℕ → PMF (List (Fin 2))
  | 0 => PMF.pure []
  | fuel + 1 => coin.bind fun bit => (tapes fuel).map (List.cons bit)

theorem step_native (code : Resources.Program) (table : Table) (c : Config) :
    coin.map (nativeStep code table c) = Resources.step code (oracle table) c := by
  unfold nativeStep Resources.step
  by_cases stopped : Resources.stopped c = true
  · have constant : (fun bit : Fin 2 => match code[c.pc]? with
        | some (.query port _) => transition code c (if port = 0 then [bit = 1] else lookup table port c.queryTape.serialize)
        | _ => transition code c []) = fun _ => c := by
      funext bit
      split <;> simp [transition, stopped]
    rw [constant]
    simp [stopped, PMF.map_const, Function.const_def]
  · simp only [stopped, Bool.false_eq_true, ↓reduceIte]
    cases hinst : code[c.pc]? with
    | none => simp [PMF.map_const, Function.const_def]
    | some inst =>
      cases inst <;> simp [oracle, transition, stopped, hinst, PMF.map_comp, PMF.map_const, Function.const_def, PMF.pure_map]
      split <;> simp [PMF.map_comp, Function.comp_def, PMF.map_const, Function.const_def, PMF.pure_map, transition, stopped, hinst]

theorem tape_semantics (code : Resources.Program) (table : Table) (fuel : ℕ) (c : Config) :
    (tapes fuel).map (runTape code table fuel c) =
      Resources.execute code (oracle table) fuel c := by
  induction fuel generalizing c with
  | zero => simp [tapes, runTape, Resources.execute, PMF.pure_map]
  | succ fuel ih =>
    simp only [tapes, PMF.map_bind, PMF.map_comp, Resources.execute, ← step_native,
      PMF.bind_map]
    congr 1
    funext bit
    simpa only [Function.comp_def, runTape, List.headD_cons, List.tail_cons] using
      ih (nativeStep code table c bit)

abbrev ports : Interface := ⟨ℕ × Bits, fun _ => Bits⟩
noncomputable abbrev service (table : Table) : Service ports where
  State := Unit
  initial := PMF.pure ()
  invoke request _ := PMF.pure ((), lookup table request.1 request.2)

/-- Finite machine instructions determine every local continuation. Randomness
is an explicit DSL sampling node; table access is an explicit service call. -/
noncomputable def lower (code : Resources.Program) : ℕ → Config → Protocol.Program ports Config
  | 0, c => .pure c
  | fuel + 1, c => .sample 2 coin fun bit =>
    if stopped c then lower code fuel c else
    match code[c.pc]? with
    | some (.query port _) =>
      if port = 0 then lower code fuel (transition code c [bit = 1])
      else .call (port, c.queryTape.serialize) fun reply => lower code fuel (transition code c reply)
    | _ => lower code fuel (transition code c [])

theorem lower_native (code : Resources.Program) (table : Table) (fuel : ℕ) (c : Config) :
    ((lower code fuel c).eval (service table) ()) =
      ((tapes fuel).map (runTape code table fuel c)).map (fun out => ((), out)) := by
  induction fuel generalizing c with
  | zero => simp [lower, Protocol.Program.eval, tapes, runTape, PMF.pure_map]
  | succ fuel ih =>
    simp only [lower, Protocol.Program.eval, tapes, PMF.map_bind, PMF.map_comp]
    congr 1
    funext bit
    have h := ih (nativeStep code table c bit)
    simp only [PMF.map_comp] at h
    convert h using 1
    by_cases hs : stopped c = true
    · have hn : nativeStep code table c bit = c := by
        unfold nativeStep
        split <;> simp [transition, hs]
      simp [hs, hn]
    · simp only [hs, ↓reduceIte]
      cases hinst : code[c.pc]? with
      | none => simp [nativeStep, hinst]
      | some inst =>
        cases inst <;> simp [nativeStep, hinst, Protocol.Program.eval, service]
        split <;> simp [nativeStep, hinst, Protocol.Program.eval, service]
    · congr 1

/-- Equality of the complete configuration, including faults, termination,
work, query count, tapes and result. It is not just output equivalence. -/
theorem lower_machine (code : Resources.Program) (table : Table) (fuel : ℕ) (c : Config) :
    (lower code fuel c).eval (service table) () =
      (Resources.execute code (oracle table) fuel c).map (fun out => ((), out)) := by
  rw [lower_native, tape_semantics]

end Dovetail.Protocol.Executable
