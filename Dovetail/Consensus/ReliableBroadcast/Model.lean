import Dovetail.Protocol.Async.Execution
import Dovetail.Primitives.Emulation
import Dovetail.Protocol.Script

/-! Validated, session-scoped asynchronous Byzantine reliable broadcast.

An honest ECHO/READY slot records one multicast; `Sent` expands it to permission
to deliver that message to any receiver. The network may delay, reorder, replay,
and duplicate messages. Faulty identities may authenticate arbitrary messages;
only eventual delivery of HONEST multicasts is required for liveness.
There is no signature primitive, trusted vote board, or quorum oracle: each
guard counts distinct identities in that receiver's own authenticated inbox.
The fault set is static. Honest local state persists and does not roll back.
-/
namespace Dovetail.Consensus.ReliableBroadcast

inductive Phase where
  | init | echo | ready
  deriving DecidableEq, Repr

structure Message (n : ℕ) (Value : Type) where
  session : ℕ
  sender : Fin n
  phase : Phase
  value : Value
  deriving DecidableEq, Repr

structure Config (n : ℕ) (Value : Type) where
  session : ℕ
  sender : Fin n
  input : Value
  faults : Finset (Fin n)
  faultBound : ℕ
  valid : Value → Bool

structure State (n : ℕ) (Value : Type) where
  started : Bool
  injected : Finset (Message n Value)
  inbox : Fin n → Finset (Message n Value)
  echoed : Fin n → Option Value
  readied : Fin n → Option Value
  delivered : Fin n → Option Value

inductive Action (n : ℕ) (Value : Type) where
  | start
  | inject (message : Message n Value)
  | receive (receiver : Fin n) (message : Message n Value)
  | echo (node : Fin n) (value : Value)
  | ready (node : Fin n) (value : Value)
  | deliver (node : Fin n) (value : Value)
  | idle
  deriving DecidableEq, Repr

variable {n : ℕ} {Value : Type} [DecidableEq Value]

def initial : State n Value := ⟨false, ∅, fun _ => ∅, fun _ => none, fun _ => none, fun _ => none⟩
def message (C : Config n Value) (i : Fin n) (phase : Phase) (v : Value) : Message n Value :=
  ⟨C.session, i, phase, v⟩

/-- Ideal authenticated point-to-point links, with honest multicast represented
by its durable local send slot. For faulty sends, no delivery obligation exists. -/
def Sent (C : Config n Value) (s : State n Value) (m : Message n Value) : Prop :=
  m.session = C.session ∧
    if m.sender ∈ C.faults then m ∈ s.injected else
      match m.phase with
      | .init => m.sender = C.sender ∧ s.started = true ∧ m.value = C.input
      | .echo => s.echoed m.sender = some m.value
      | .ready => s.readied m.sender = some m.value

instance (C : Config n Value) (s : State n Value) (m : Message n Value) : Decidable (Sent C s m) := by
  unfold Sent
  cases m.phase <;> infer_instance

def voters (C : Config n Value) (s : State n Value) (i : Fin n) (p : Phase) (v : Value) : Finset (Fin n) :=
  Finset.univ.filter (fun j => message C j p v ∈ s.inbox i)

def senders (C : Config n Value) (s : State n Value) (p : Phase) (v : Value) : Finset (Fin n) :=
  Finset.univ.filter (fun j => Sent C s (message C j p v))

def honest (C : Config n Value) : Finset (Fin n) := Finset.univ \ C.faults

def StartEnabled (C : Config n Value) (s : State n Value) : Prop :=
  C.sender ∉ C.faults ∧ s.started = false ∧ C.valid C.input = true
def EchoEnabled (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value) : Prop :=
  i ∉ C.faults ∧ s.echoed i = none ∧ C.valid v = true ∧ message C C.sender .init v ∈ s.inbox i
def ReadyEnabled (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value) : Prop :=
  i ∉ C.faults ∧ s.readied i = none ∧ C.valid v = true ∧
    (n - C.faultBound ≤ (voters C s i .echo v).card ∨
      C.faultBound + 1 ≤ (voters C s i .ready v).card)
def DeliverEnabled (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value) : Prop :=
  i ∉ C.faults ∧ s.delivered i = none ∧ C.valid v = true ∧
    2 * C.faultBound + 1 ≤ (voters C s i .ready v).card

instance (C : Config n Value) (s : State n Value) : Decidable (StartEnabled C s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value) : Decidable (EchoEnabled C s i v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value) : Decidable (ReadyEnabled C s i v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance (C : Config n Value) (s : State n Value) (i : Fin n) (v : Value) : Decidable (DeliverEnabled C s i v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def step (C : Config n Value) (s : State n Value) : Action n Value → State n Value
  | .start => if StartEnabled C s then {s with started := true} else s
  | .inject m => if m.sender ∈ C.faults then {s with injected := insert m s.injected} else s
  | .receive i m => if Sent C s m then {s with inbox := Function.update s.inbox i (insert m (s.inbox i))} else s
  | .echo i v => if EchoEnabled C s i v then {s with echoed := Function.update s.echoed i (some v)} else s
  | .ready i v => if ReadyEnabled C s i v then {s with readied := Function.update s.readied i (some v)} else s
  | .deliver i v => if DeliverEnabled C s i v then {s with delivered := Function.update s.delivered i (some v)} else s
  | .idle => s

/-- These are the tasks subject to fairness. Faulty sends and deliveries of
faulty messages are deliberately excluded: a Byzantine party may remain silent. -/
def Enabled (C : Config n Value) (s : State n Value) : Action n Value → Prop
  | .start => StartEnabled C s
  | .receive i m => i ∉ C.faults ∧ m.sender ∉ C.faults ∧ Sent C s m ∧ m ∉ s.inbox i
  | .echo i v => EchoEnabled C s i v
  | .ready i v => ReadyEnabled C s i v
  | .deliver i v => DeliverEnabled C s i v
  | .inject _ | .idle => False

abbrev Run (C : Config n Value) := Protocol.Async.Execution initial (step C)
def Resilient (C : Config n Value) : Prop := C.faults.card ≤ C.faultBound ∧ 3 * C.faultBound < n

instance (C : Config n Value) : Decidable (Resilient C) :=
  inferInstanceAs (Decidable (_ ∧ _))

def execute (C : Config n Value) (commands : List (Action n Value)) : State n Value :=
  commands.foldl (step C) initial

theorem interpreter_eq (C : Config n Value) (commands : List (Action n Value)) :
    Protocol.Program.run (Protocol.commandService initial (step C)) (Protocol.script commands) =
      PMF.pure (execute C commands, ()) := Protocol.run_script initial (step C) commands

@[simp] theorem mem_voters (C : Config n Value) (s : State n Value) (i j : Fin n) (p : Phase) (v : Value) :
    j ∈ voters C s i p v ↔ message C j p v ∈ s.inbox i := by simp [voters]
@[simp] theorem mem_senders (C : Config n Value) (s : State n Value) (i : Fin n) (p : Phase) (v : Value) :
    i ∈ senders C s p v ↔ Sent C s (message C i p v) := by simp [senders]
omit [DecidableEq Value] in
@[simp] theorem mem_honest (C : Config n Value) (i : Fin n) : i ∈ honest C ↔ i ∉ C.faults := by simp [honest]

omit [DecidableEq Value] in
theorem honest_card (C : Config n Value) : (honest C).card = n - C.faults.card := by
  simp [honest, Finset.card_sdiff_of_subset (Finset.subset_univ _)]

theorem stale_message_rejected (C : Config n Value) (s : State n Value) (i : Fin n) (m : Message n Value)
    (stale : m.session ≠ C.session) : step C s (.receive i m) = s := by simp [step, Sent, stale]

theorem spoofed_send_rejected (C : Config n Value) (s : State n Value) (m : Message n Value)
    (uncompromised : m.sender ∉ C.faults) : step C s (.inject m) = s := by simp [step, uncompromised]

theorem repeated_receive_idempotent (C : Config n Value) (s : State n Value) (i : Fin n) (m : Message n Value)
    (already : m ∈ s.inbox i) : step C s (.receive i m) = s := by
  simp only [step]
  split
  · have same : Function.update s.inbox i (insert m (s.inbox i)) = s.inbox := by
      rw [Finset.insert_eq_of_mem already, Function.update_eq_self]
    rw [same]
  · rfl
end Dovetail.Consensus.ReliableBroadcast
