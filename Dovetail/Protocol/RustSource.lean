import Dovetail.Protocol.RustMachine

/-! Structured source semantics and a translation validator for control-flow
lowering. The source machine has syntax and continuations, not program counters.
The validator checks every target instruction against its source continuation.
It does not trust the lowering algorithm, and covers arbitrary input histories. -/
namespace Dovetail.Protocol.RustMachine

inductive Command where
  | set (destination : Nat) (value : Expr)
  | call (effect : Effect) (arguments : List Expr) (destination : Nat)
  | skip
  | seq (first rest : Command)
  | branch (condition : Expr) (yes no : Command)
  | loop (condition : Expr) (body : Command)
  | breakLoop | continueLoop
  | ret (value : Expr)
  deriving DecidableEq, Repr

inductive Control where
  | done
  | seq (command : Command) (tail : Control)
  | loop (condition : Expr) (body : Command) (after : Control)
  deriving DecidableEq, Repr

def prepend : Command → Control → Control
  | .skip, tail => tail
  | .seq first rest, tail => prepend first (prepend rest tail)
  | .loop condition body, tail => .loop condition body tail
  | command, tail => .seq command tail

def breakTo : Control → Control
  | .done => .done
  | .seq _ tail => breakTo tail
  | .loop _ _ after => after

def continueTo : Control → Control
  | .done => .done
  | .seq _ tail => continueTo tail
  | .loop condition body after => .loop condition body after

inductive SourceInstruction where
  | set (destination : Nat) (value : Expr) (next : Control)
  | call (effect : Effect) (arguments : List Expr) (destination : Nat) (next : Control)
  | branch (condition : Expr) (yes no : Control)
  | jump (next : Control)
  | halt (value : Expr)
  deriving DecidableEq, Repr

def sourceInstruction : Control → Option SourceInstruction
  | .done => none
  | .loop condition body after =>
    some (.branch condition (prepend body (.loop condition body after)) after)
  | .seq command tail => match command with
    | .set dst value => some (.set dst value tail)
    | .call effect args dst => some (.call effect args dst tail)
    | .branch condition yes no => some (.branch condition (prepend yes tail) (prepend no tail))
    | .breakLoop => some (.jump (breakTo tail))
    | .continueLoop => some (.jump (continueTo tail))
    | .ret value => some (.halt value)
    | .loop _ _ | .skip | .seq _ _ => none -- keep: prepend installs a loop continuation instead.

inductive SourceStatus where
  | running
  | waiting (request : Request) (destination : Nat) (next : Control)
  | returned (value : Nat)
  | fault (code : Nat)
  | cancelled
  deriving DecidableEq, Repr

structure SourceState where
  control : Control
  registers : List Nat
  status : SourceStatus := .running
  cancelRequested : Bool := false
  deriving DecidableEq, Repr

def sourceStore (s : SourceState) (destination value : Nat) (next : Control) : SourceState :=
  if destination < s.registers.length ∧ value < wordLimit then
    {s with control := next, registers := s.registers.set destination value, status := .running}
  else {s with status := .fault 1}

def sourceExecute (instruction : SourceInstruction) (s : SourceState) : SourceState :=
  match instruction with
  | .set dst expression next =>
    match expression.eval s.registers with
    | none => {s with status := .fault 1}
    | some value => sourceStore s dst value next
  | .branch expression yes no =>
    match expression.eval s.registers with
    | none => {s with status := .fault 1}
    | some value => {s with control := if value = 0 then no else yes}
  | .jump next => {s with control := next}
  | .call effect arguments dst next =>
    if s.cancelRequested then {s with status := .cancelled} else
    match arguments.mapM (Expr.eval s.registers) with
    | none => {s with status := .fault 1}
    | some values =>
      if values.length = effect.arity then
        {s with status := .waiting ⟨effect, values⟩ dst next}
      else {s with status := .fault 2}
  | .halt expression =>
    match expression.eval s.registers with
    | none => {s with status := .fault 1}
    | some value => {s with status := .returned value}

def sourceStep (s : SourceState) (input : Input) : SourceState :=
  match s.status with
  | .returned _ | .fault _ | .cancelled => s
  | .waiting _ dst next =>
    match input with
    | .tick => s
    | .cancel => {s with status := .cancelled}
    | .failure code => {s with status := .fault code}
    | .reply value => sourceStore s dst value next
  | .running =>
    match input with
    | .cancel => {s with cancelRequested := true}
    | .reply _ | .failure _ => {s with status := .fault 3}
    | .tick =>
      match sourceInstruction s.control with
      | none => {s with status := .fault 2}
      | some instruction => sourceExecute instruction s

def controlAt (controls : List Control) (pc : Nat) : Control := controls[pc]?.getD .done

def relocate (labels : Nat → Control) : Instruction → SourceInstruction
  | .set dst value next => .set dst value (labels next)
  | .branch condition yes no => .branch condition (labels yes) (labels no)
  | .jump next => .jump (labels next)
  | .call effect args dst next => .call effect args dst (labels next)
  | .halt value => .halt value

def eraseStatus (labels : Nat → Control) : Status → SourceStatus
  | .running => .running
  | .waiting request dst next => .waiting request dst (labels next)
  | .returned value => .returned value
  | .fault code => .fault code
  | .cancelled => .cancelled

def eraseState (labels : Nat → Control) (s : State) : SourceState :=
  ⟨labels s.pc, s.registers, eraseStatus labels s.status, s.cancelRequested⟩

/-- Finite, decidable evidence; the CFG builder is outside the trusted base. -/
def LoweringCertificate (body : Command) (entry : Nat)
    (code : List Instruction) (controls : List Control) : Prop :=
  controlAt controls entry = prepend body .done ∧ code.length = controls.length ∧
  ∀ pc ∈ List.range code.length,
    sourceInstruction (controlAt controls pc) = (code[pc]?).map (relocate (controlAt controls))

instance (body : Command) (entry : Nat) (code : List Instruction) (controls : List Control) :
    Decidable (LoweringCertificate body entry code controls) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ pc ∈ List.range code.length, _))

theorem erase_store (labels : Nat → Control) (s : State) (dst value next : Nat) :
    eraseState labels (store s dst value next) = sourceStore (eraseState labels s) dst value (labels next) := by
  by_cases h : dst < s.registers.length ∧ value < wordLimit
  <;> simp [store, sourceStore, eraseState, eraseStatus, h]

theorem erase_execute (labels : Nat → Control) (instruction : Instruction) (s : State) :
    eraseState labels (execute instruction s) = sourceExecute (relocate labels instruction) (eraseState labels s) := by
  cases instruction with
  | set dst expression next =>
    simp only [execute, relocate, sourceExecute, eraseState]
    cases expression.eval s.registers <;> simp [eraseState, eraseStatus, store, sourceStore]
    split <;> rfl
  | branch expression yes no =>
    simp only [execute, relocate, sourceExecute, eraseState]
    cases expression.eval s.registers with
    | none => rfl
    | some value => by_cases h : value = 0 <;> simp [h, eraseState]
  | jump next => rfl
  | call effect args dst next =>
    simp only [execute, relocate, sourceExecute, eraseState]
    by_cases h : s.cancelRequested = true
    · simp [h, eraseState, eraseStatus]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases args.mapM (Expr.eval s.registers) with
      | none => rfl
      | some values => by_cases a : values.length = effect.arity <;> simp [a, eraseState, eraseStatus]
  | halt expression =>
    simp only [execute, relocate, sourceExecute, eraseState]
    cases expression.eval s.registers <;> rfl

theorem lowering_lookup {body entry code controls} (certificate : LoweringCertificate body entry code controls)
    (pc : Nat) : sourceInstruction (controlAt controls pc) = (code[pc]?).map (relocate (controlAt controls)) := by
  by_cases h : pc < code.length
  · exact certificate.2.2 pc (List.mem_range.mpr h)
  · have hc : code[pc]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
    have hs : controls[pc]? = none := List.getElem?_eq_none (by simpa [← certificate.2.1] using Nat.le_of_not_gt h)
    simp [controlAt, hc, hs, sourceInstruction]

theorem lowering_step {body entry code controls} (certificate : LoweringCertificate body entry code controls)
    (s : State) (input : Input) :
    eraseState (controlAt controls) (step code s input) = sourceStep (eraseState (controlAt controls) s) input := by
  cases h : s.status with
  | returned value | fault value | cancelled => simp [step, sourceStep, eraseState, eraseStatus, h]
  | waiting request dst next =>
    cases input <;> simp [step, sourceStep, eraseState, eraseStatus, h, store, sourceStore]
    split <;> simp [eraseStatus]
  | running =>
    cases input with
    | cancel | reply value | failure value => simp [step, sourceStep, eraseState, eraseStatus, h]
    | tick =>
      simp only [step, h, sourceStep, eraseState, eraseStatus]
      rw [lowering_lookup certificate]
      cases hcode : code[s.pc]? with
      | none => rfl
      | some instruction => simpa only [Option.map, eraseState, eraseStatus, h] using erase_execute (controlAt controls) instruction s

theorem lowering_execution {body entry code controls} (certificate : LoweringCertificate body entry code controls)
    (s : State) (inputs : List Input) :
    eraseState (controlAt controls) (run code s inputs) = inputs.foldl sourceStep (eraseState (controlAt controls) s) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih => simp only [run, List.foldl_cons, ih, lowering_step certificate]

/-- A port observer sees effects and completion, never registers or control labels. -/
inductive Observation where
  | running
  | waiting (request : Request)
  | returned (value : Nat)
  | fault (code : Nat)
  | cancelled
  deriving DecidableEq, Repr

def observe : State → Observation
  | ⟨_, _, .running, _⟩ => .running
  | ⟨_, _, .waiting request _ _, _⟩ => .waiting request
  | ⟨_, _, .returned value, _⟩ => .returned value
  | ⟨_, _, .fault code, _⟩ => .fault code
  | ⟨_, _, .cancelled, _⟩ => .cancelled

def sourceObserve : SourceState → Observation
  | ⟨_, _, .running, _⟩ => .running
  | ⟨_, _, .waiting request _ _, _⟩ => .waiting request
  | ⟨_, _, .returned value, _⟩ => .returned value
  | ⟨_, _, .fault code, _⟩ => .fault code
  | ⟨_, _, .cancelled, _⟩ => .cancelled

theorem observe_erasure (labels : Nat → Control) (s : State) :
    sourceObserve (eraseState labels s) = observe s := by
  cases s with | mk pc registers status cancel => cases status <;> rfl

def trace (code : List Instruction) : State → List Input → List Observation
  | _, [] => []
  | s, input :: rest => let next := step code s input; observe next :: trace code next rest

def sourceTrace : SourceState → List Input → List Observation
  | _, [] => []
  | s, input :: rest => let next := sourceStep s input; sourceObserve next :: sourceTrace next rest

theorem lowering_trace {body entry code controls} (certificate : LoweringCertificate body entry code controls)
    (s : State) (inputs : List Input) :
    sourceTrace (eraseState (controlAt controls) s) inputs = trace code s inputs := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih =>
    simp only [sourceTrace, trace, ← lowering_step certificate, observe_erasure, ih]

/-- Arbitrary infinite input schedules, including ones that stall forever. -/
def stateAt (code : List Instruction) (initial : State) (inputs : Nat → Input) : Nat → State
  | 0 => initial
  | t + 1 => step code (stateAt code initial inputs t) (inputs t)

def sourceStateAt (initial : SourceState) (inputs : Nat → Input) : Nat → SourceState
  | 0 => initial
  | t + 1 => sourceStep (sourceStateAt initial inputs t) (inputs t)

theorem lowering_stream {body entry code controls} (certificate : LoweringCertificate body entry code controls)
    (s : State) (inputs : Nat → Input) (t : Nat) :
    eraseState (controlAt controls) (stateAt code s inputs t) =
      sourceStateAt (eraseState (controlAt controls) s) inputs t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [stateAt, sourceStateAt, lowering_step certificate, ih]

/-- Progress is preserved, rather than inferred from a finite successful run.
The predicate can express completion, a published effect, or a visible failure. -/
theorem lowering_eventually {body entry code controls} (certificate : LoweringCertificate body entry code controls)
    (s : State) (inputs : Nat → Input) (P : Observation → Prop) :
    (∃ t, P (observe (stateAt code s inputs t))) ↔
    (∃ t, P (sourceObserve (sourceStateAt (eraseState (controlAt controls) s) inputs t))) := by
  simp only [← lowering_stream certificate, observe_erasure]

end Dovetail.Protocol.RustMachine
