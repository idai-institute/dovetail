import Dovetail.Consensus.ReliableBroadcast.Specification
import Dovetail.Protocol.Process

/-! Honest broadcast handlers are actual local `Process` programs. Their input
contains only a node's inbox and its durable send/decision slots. The handler
cannot inspect the fault set, another node's memory, or the global send relation.
The substrate chooses one handler activation, authenticates network delivery,
and commits the emitting node's own slots. Scheduling grants are inputs to this
actor interpreter, not the pre-environment activation mask of `Processes.run`.
-/
namespace Dovetail.Consensus.ReliableBroadcast
namespace Programs
variable {n : ℕ} {Value : Type} [DecidableEq Value]

inductive Instruction (Value : Type) where
  | start | echo (v : Value) | ready (v : Value) | deliver (v : Value)
  deriving DecidableEq, Repr

structure Memory (Value : Type) where
  started : Bool
  echoed : Option Value
  readied : Option Value
  delivered : Option Value
  deriving DecidableEq, Repr

structure Public (n : ℕ) (Value : Type) where
  session : ℕ
  sender : Fin n
  faultBound : ℕ
  valid : Value → Bool

/-- The designated source's input is passed privately, never in other nodes' views. -/
def parameters (C : Config n Value) : Public n Value :=
  ⟨C.session, C.sender, C.faultBound, C.valid⟩

def localMemory (C : Config n Value) (s : State n Value) (i : Fin n) : Memory Value :=
  ⟨if i = C.sender then s.started else false, s.echoed i, s.readied i, s.delivered i⟩

def count (P : Public n Value) (inbox : Finset (Message n Value)) (phase : Phase) (v : Value) : ℕ :=
  (Finset.univ.filter (fun j => (⟨P.session, j, phase, v⟩ : Message n Value) ∈ inbox)).card

def handle (P : Public n Value) (i : Fin n) (input : Option Value)
    (inbox : Finset (Message n Value)) (m : Memory Value) : Instruction Value → Memory Value
  | .start => if i = P.sender ∧ m.started = false then
      match input with
      | some v => if P.valid v then {m with started := true} else m
      | none => m
    else m
  | .echo v => if m.echoed = none ∧ P.valid v = true ∧
      (⟨P.session, P.sender, .init, v⟩ : Message n Value) ∈ inbox
      then {m with echoed := some v} else m
  | .ready v => if m.readied = none ∧ P.valid v = true ∧
      (n - P.faultBound ≤ count P inbox .echo v ∨ P.faultBound + 1 ≤ count P inbox .ready v)
      then {m with readied := some v} else m
  | .deliver v => if m.delivered = none ∧ P.valid v = true ∧
      2 * P.faultBound + 1 ≤ count P inbox .ready v
      then {m with delivered := some v} else m

noncomputable def program (P : Public n Value) (i : Fin n) :
    Protocol.Process (Option Value) (Finset (Message n Value) × Instruction Value)
      (Memory Value) (Memory Value) where
  initial _ := PMF.pure ⟨false, none, none, none⟩
  resume input memory := .observe fun view =>
    let next := handle P i input view.1 memory view.2
    .emit next next

theorem program_eval (P : Public n Value) (i : Fin n) (input : Option Value)
    (inbox : Finset (Message n Value)) (m : Memory Value) (instruction : Instruction Value) :
    ((program P i).resume input m).eval m (inbox, instruction) =
      PMF.pure (handle P i input inbox m instruction, handle P i input inbox m instruction) := rfl

/-- Only the activated principal's persistent slots can be committed. -/
def commit (C : Config n Value) (s : State n Value) (i : Fin n) (m : Memory Value) : State n Value :=
  { s with started := if i = C.sender then m.started else s.started
           echoed := Function.update s.echoed i m.echoed
           readied := Function.update s.readied i m.readied
           delivered := Function.update s.delivered i m.delivered }

omit [DecidableEq Value] in
@[simp] theorem commit_unchanged (C : Config n Value) (s : State n Value) (i : Fin n) :
    commit C s i (localMemory C s i) = s := by
  simp only [commit, localMemory, Function.update_eq_self]
  by_cases h : i = C.sender <;> simp [h]

def activate (C : Config n Value) (s : State n Value) (i : Fin n) (instruction : Instruction Value) : State n Value :=
  if i ∈ C.faults then s else
    commit C s i (handle (parameters C) i (if i = C.sender then some C.input else none)
      (s.inbox i) (localMemory C s i) instruction)

def command (C : Config n Value) (i : Fin n) : Instruction Value → Action n Value
  | .start => if i = C.sender then .start else .idle
  | .echo v => .echo i v
  | .ready v => .ready i v
  | .deliver v => .deliver i v

/-- The program's local vote count is the model's voter filter for the same inbox. -/
theorem count_message (C : Config n Value) (inbox : Finset (Message n Value)) (p : Phase)
    (v : Value) :
    count ⟨C.session, C.sender, C.faultBound, C.valid⟩ inbox p v =
      (Finset.univ.filter (fun j => message C j p v ∈ inbox)).card :=
  rfl

/-- Refinement for every state and every scheduling grant; honest code supplies
all protocol guards, while the substrate enforces only identity and persistence. -/
theorem activate_eq (C : Config n Value) (s : State n Value) (i : Fin n) (a : Instruction Value) :
    activate C s i a = step C s (command C i a) := by
  cases s
  rename_i started injected inbox echoed readied delivered
  let s : State n Value := ⟨started, injected, inbox, echoed, readied, delivered⟩
  change activate C s i a = step C s (command C i a)
  cases a with
  | start =>
    by_cases hi : i = C.sender
    · subst i
      by_cases hf : C.sender ∈ C.faults <;>
        by_cases hs : s.started = false <;> by_cases hv : C.valid C.input = true <;>
        simp_all [activate, command, step, StartEnabled, handle, parameters, localMemory, commit, s]
    · simp [activate, command, hi, handle, parameters, step, commit_unchanged]
  | echo v =>
    by_cases hf : i ∈ C.faults <;>
      by_cases he : s.echoed i = none ∧ C.valid v = true ∧ message C C.sender .init v ∈ s.inbox i <;>
      by_cases hi : i = C.sender <;>
      simp_all [activate, command, step, EchoEnabled, handle, parameters, localMemory, message, commit, s] <;> split_ifs <;> simp_all
  | ready v =>
    by_cases hf : i ∈ C.faults <;>
      by_cases he : s.readied i = none ∧ C.valid v = true ∧
        (n - C.faultBound ≤ (voters C s i .echo v).card ∨ C.faultBound + 1 ≤ (voters C s i .ready v).card) <;>
      by_cases hi : i = C.sender <;>
      simp_all [activate, command, step, ReadyEnabled, handle, parameters, localMemory, count_message, voters, message, commit, s] <;> split_ifs <;> simp_all
  | deliver v =>
    by_cases hf : i ∈ C.faults <;>
      by_cases he : s.delivered i = none ∧ C.valid v = true ∧
        2 * C.faultBound + 1 ≤ (voters C s i .ready v).card <;>
      by_cases hi : i = C.sender <;>
      simp_all [activate, command, step, DeliverEnabled, handle, parameters, localMemory, count_message, voters, message, commit, s] <;> split_ifs <;> simp_all

/-- The actor interpreter evaluates the declared Process, then commits its output. -/
noncomputable def interpretActivation (C : Config n Value) (s : State n Value)
    (i : Fin n) (a : Instruction Value) : PMF (State n Value) :=
  if i ∈ C.faults then PMF.pure s else
    (((program (parameters C) i).resume (if i = C.sender then some C.input else none)
      (localMemory C s i)).eval (localMemory C s i) (s.inbox i, a)).map (fun out => commit C s i out.2)

theorem interpreter_refines (C : Config n Value) (s : State n Value) (i : Fin n) (a : Instruction Value) :
    interpretActivation C s i a = PMF.pure (step C s (command C i a)) := by
  rw [← activate_eq]
  simp only [interpretActivation, program_eval, activate]
  split <;> simp [PMF.pure_map]

/-- One event at a time: network operations belong to the substrate; local
operations are executed by the selected participant's declared Process. -/
noncomputable def interpret (C : Config n Value) (s : State n Value) : Action n Value → PMF (State n Value)
  | .start => interpretActivation C s C.sender .start
  | .echo i v => interpretActivation C s i (.echo v)
  | .ready i v => interpretActivation C s i (.ready v)
  | .deliver i v => interpretActivation C s i (.deliver v)
  | a => PMF.pure (step C s a)

theorem interpret_eq (C : Config n Value) (s : State n Value) (a : Action n Value) :
    interpret C s a = PMF.pure (step C s a) := by
  cases a <;> simp [interpret, interpreter_refines, command]

noncomputable def run (C : Config n Value) (s : State n Value) : List (Action n Value) → PMF (State n Value)
  | [] => PMF.pure s
  | a :: rest => (interpret C s a).bind (fun next => run C next rest)

theorem run_refines (C : Config n Value) (s : State n Value) (actions : List (Action n Value)) :
    run C s actions = PMF.pure (actions.foldl (step C) s) := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih => simp [run, interpret_eq, PMF.pure_bind, ih]

theorem run_safe (C : Config n Value) (bound : C.faults.card ≤ C.faultBound)
    (actions : List (Action n Value)) (s : State n Value) (possible : s ∈ (run C initial actions).support) :
    Safe C s := by
  rw [run_refines] at possible
  have eq : s = actions.foldl (step C) initial := by simpa using possible
  subst s
  exact execute_safe C bound actions

end Programs
end Dovetail.Consensus.ReliableBroadcast
