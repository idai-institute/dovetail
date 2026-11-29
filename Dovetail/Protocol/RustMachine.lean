import Lean

/-! Explicit scalar Rust channel machines. The frontend is a trusted exporter;
this module proves encoding and execution correspondence for its machine output.
Neither source extraction nor the native Rust runtime is certified by that theorem.
All local steps are total. Waiting, faults and completion retain their probability
mass. Environment replies are explicit and are not automatically trustworthy. -/
namespace Dovetail.Protocol.RustMachine

def wordLimit : Nat := 18446744073709551616

inductive Binary where
  | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge | and | or
  deriving DecidableEq, Repr

inductive Expr where
  | constant (value : Nat)
  | register (index : Nat)
  | binary (op : Binary) (left right : Expr)
  deriving DecidableEq, Repr

def checked (value : Nat) : Option Nat := if value < wordLimit then some value else none

def evalBinary (op : Binary) (a b : Nat) : Option Nat :=
  match op with
  | .add => checked (a + b)
  | .sub => if b ≤ a then some (a - b) else none
  | .mul => checked (a * b)
  | .div => if b = 0 then none else some (a / b)
  | .rem => if b = 0 then none else some (a % b)
  | .eq => some (if a = b then 1 else 0)
  | .ne => some (if a ≠ b then 1 else 0)
  | .lt => some (if a < b then 1 else 0)
  | .le => some (if a ≤ b then 1 else 0)
  | .gt => some (if a > b then 1 else 0)
  | .ge => some (if a ≥ b then 1 else 0)
  | .and => some (if a ≠ 0 ∧ b ≠ 0 then 1 else 0)
  | .or => some (if a ≠ 0 ∨ b ≠ 0 then 1 else 0)

def Expr.eval (registers : List Nat) : Expr → Option Nat
  | .constant n => checked n
  | .register n => registers[n]? >>= checked
  | .binary op left right => do
    let a ← left.eval registers
    -- keep: Rust short circuiting is observable when the right operand faults.
    if op = .and ∧ a = 0 then return 0
    if op = .or ∧ a ≠ 0 then return 1
    let b ← right.eval registers
    evalBinary op a b

inductive Effect where
  | send | recv | recvUntil | sleepUntil | sample | service | yieldNow
  | spawn | join | cancel | emit
  deriving DecidableEq, Repr

def Effect.arity : Effect → Nat
  | .send | .recvUntil | .service | .spawn => 2
  | .yieldNow => 0
  | _ => 1

structure Request where
  effect : Effect
  arguments : List Nat
  deriving DecidableEq, Repr

inductive Instruction where
  | set (destination : Nat) (value : Expr) (next : Nat)
  | branch (condition : Expr) (yes no : Nat)
  | jump (next : Nat)
  | call (effect : Effect) (arguments : List Expr) (destination next : Nat)
  | halt (value : Expr)
  deriving DecidableEq, Repr

inductive Status where
  | running
  | waiting (request : Request) (destination next : Nat)
  | returned (value : Nat)
  | fault (code : Nat)
  | cancelled
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  registers : List Nat
  status : Status := .running
  cancelRequested : Bool := false
  deriving DecidableEq, Repr

inductive Input where
  | tick
  | reply (value : Nat)
  | failure (code : Nat)
  | cancel
  deriving DecidableEq, Repr

def store (s : State) (destination value next : Nat) : State :=
  if destination < s.registers.length ∧ value < wordLimit then
    {s with pc := next, registers := s.registers.set destination value, status := .running}
  else {s with status := .fault 1}

def execute (instruction : Instruction) (s : State) : State :=
  match instruction with
  | .set dst expression next =>
    match expression.eval s.registers with
    | none => {s with status := .fault 1}
    | some value => store s dst value next
  | .branch expression yes no =>
    match expression.eval s.registers with
    | none => {s with status := .fault 1}
    | some value => {s with pc := if value = 0 then no else yes}
  | .jump next => {s with pc := next}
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

def step (code : List Instruction) (s : State) (input : Input) : State :=
  match s.status with
  | .returned _ | .fault _ | .cancelled => s
  | .waiting _ dst next =>
    match input with
    | .tick => s
    | .cancel => {s with status := .cancelled}
    | .failure code => {s with status := .fault code}
    | .reply value => store s dst value next
  | .running =>
    match input with
    | .cancel => {s with cancelRequested := true}
    | .reply _ | .failure _ => {s with status := .fault 3}
    | .tick =>
      match code[s.pc]? with
      | none => {s with status := .fault 2}
      | some instruction => execute instruction s

def run (code : List Instruction) : State → List Input → State
  | s, [] => s
  | s, input :: rest => run code (step code s input) rest

theorem waiting_tick (code : List Instruction) (s : State) (r : Request) (d n : Nat)
    (h : s.status = .waiting r d n) : step code s .tick = s := by simp [step, h]

theorem returned_absorbing (code : List Instruction) (s : State) (v : Nat)
    (h : s.status = .returned v) (input : Input) : step code s input = s := by simp [step, h]

theorem cancel_waiting (code : List Instruction) (s : State) (r : Request) (d n : Nat)
    (h : s.status = .waiting r d n) : (step code s .cancel).status = .cancelled := by simp [step, h]

/- keep: The portable object format uses independent opcodes. Malformed encodings
are rejected; a certificate identifies exactly which machine was decoded. -/
structure ObjectInstruction where
  opcode : Nat
  destination : Nat
  arguments : List Expr
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr

def effectCode : Effect → Nat
  | .send => 4 | .recv => 5 | .recvUntil => 6 | .sleepUntil => 7
  | .sample => 8 | .service => 9 | .yieldNow => 10 | .spawn => 11
  | .join => 12 | .cancel => 13 | .emit => 14

def decodeEffect : Nat → Option Effect
  | 4 => some .send | 5 => some .recv | 6 => some .recvUntil | 7 => some .sleepUntil
  | 8 => some .sample | 9 => some .service | 10 => some .yieldNow | 11 => some .spawn
  | 12 => some .join | 13 => some .cancel | 14 => some .emit | _ => none

def encode : Instruction → ObjectInstruction
  | .set dst value next => ⟨0, dst, [value], next, next⟩
  | .branch value yes no => ⟨1, 0, [value], yes, no⟩
  | .jump next => ⟨2, 0, [], next, 0⟩
  | .halt value => ⟨3, 0, [value], 0, 0⟩
  | .call effect args dst next => ⟨effectCode effect, dst, args, next, next⟩

def decode (instruction : ObjectInstruction) : Option Instruction := do
  match instruction.opcode, instruction.arguments with
  | 0, [value] => return .set instruction.destination value instruction.yes
  | 1, [value] => return .branch value instruction.yes instruction.no
  | 2, [] => return .jump instruction.yes
  | 3, [value] => return .halt value
  | _, args =>
    let effect ← decodeEffect instruction.opcode
    return .call effect args instruction.destination instruction.yes

theorem decode_encode (instruction : Instruction) : decode (encode instruction) = some instruction := by
  cases instruction with
  | call effect args dst next => cases effect <;> rfl
  | _ => rfl

def decodeProgram (object : List ObjectInstruction) : Option (List Instruction) := object.mapM decode

theorem decode_program (code : List Instruction) : decodeProgram (code.map encode) = some code := by
  induction code with
  | nil => rfl
  | cons instruction rest ih =>
    simp only [List.map_cons, decodeProgram, List.mapM_cons, decode_encode] at *
    simp [ih]

def Certificate (source : List Instruction) (object : List ObjectInstruction) : Prop :=
  decodeProgram object = some source

instance (source : List Instruction) (object : List ObjectInstruction) :
    Decidable (Certificate source object) :=
  inferInstanceAs (Decidable (decodeProgram object = some source))

def objectStep (object : List ObjectInstruction) (s : State) (input : Input) : State :=
  match decodeProgram object with
  | some code => step code s input
  | none => {s with status := .fault 2}

theorem step_correspondence {source : List Instruction} {object : List ObjectInstruction}
    (certificate : Certificate source object) (s : State) (input : Input) :
    objectStep object s input = step source s input := by
  simp [objectStep, Certificate] at *
  rw [certificate]

theorem execution_correspondence {source : List Instruction} {object : List ObjectInstruction}
    (certificate : Certificate source object) (s : State) (inputs : List Input) :
    inputs.foldl (objectStep object) s = run source s inputs := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih =>
    simp only [List.foldl_cons, run, step_correspondence certificate]
    exact ih _

end Dovetail.Protocol.RustMachine
