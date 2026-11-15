import Dovetail.Channels
import Dovetail.Protocol.Language

/-! Operational typed FIFO networking. Identity is supplied by the scheduler/port,
not a payload field. Raw actions contain no capability proofs; the interpreter checks
permissions and returns rejection. Authentication/secrecy are substrate assumptions
of these ports, not claims about arbitrary physical networks. -/
noncomputable section
namespace Dovetail.Protocol.Network
open scoped Classical
variable {n : ℕ} {Channel : Type} (C : ChannelSystem (Fin n) Channel)

structure Envelope (c : Channel) where
  sender : Fin n
  payload : C.Message c

inductive Action where
  | send (channel : Channel) (payload : C.Message channel)
  | receive (channel : Channel)
  | idle
  | malformed

inductive Reply where
  | delivered (channel : Channel) (message : Envelope C channel)
  | sent
  | empty
  | rejected
  | idle

inductive Event where
  | sent (sender : Fin n) (channel : Channel) (payload : C.Message channel)
  | delivered (recipient : Fin n) (channel : Channel) (message : Envelope C channel)
  | rejected (caller : Fin n)

structure State where
  queues : (c : Channel) → List (Envelope C c)
  replies : Fin n → Reply C

def initial : State C := ⟨fun _ => [], fun _ => .idle⟩

/-- One authenticated port activation. A caller cannot choose the sender recorded
    on its envelope or access another caller's reply slot. -/
def invoke (s : State C) (i : Fin n) (action : Action C) : State C × List (Event C) :=
  match action with
  | .idle => ({s with replies := Function.update s.replies i .idle}, [])
  | .malformed => ({s with replies := Function.update s.replies i .rejected}, [.rejected i])
  | .send c payload =>
    if C.maySend i c then
      (⟨Function.update s.queues c (s.queues c ++ [⟨i, payload⟩]),
        Function.update s.replies i .sent⟩, [.sent i c payload])
    else ({s with replies := Function.update s.replies i .rejected}, [.rejected i])
  | .receive c =>
    if C.mayReceive i c then
      match s.queues c with
      | [] => ({s with replies := Function.update s.replies i .empty}, [])
      | message :: tail =>
        (⟨Function.update s.queues c tail, Function.update s.replies i (.delivered c message)⟩,
          [.delivered i c message])
    else ({s with replies := Function.update s.replies i .rejected}, [.rejected i])

theorem unauthorized_send (s : State C) (i : Fin n) (c : Channel) (m : C.Message c)
    (denied : ¬ C.maySend i c) :
    (invoke C s i (.send c m)).1.queues = s.queues ∧
    (invoke C s i (.send c m)).1.replies i = .rejected := by
  simp [invoke, denied]

theorem unauthorized_receive (s : State C) (i : Fin n) (c : Channel)
    (denied : ¬ C.mayReceive i c) :
    (invoke C s i (.receive c)).1.queues = s.queues ∧
    (invoke C s i (.receive c)).1.replies i = .rejected := by
  simp [invoke, denied]

theorem other_reply_unchanged (s : State C) (i j : Fin n) (different : j ≠ i) (a : Action C) :
    (invoke C s i a).1.replies j = s.replies j := by
  cases a with
  | idle => simp [invoke, different]
  | malformed => simp [invoke, different]
  | send c m => simp only [invoke]; split <;> simp [different]
  | receive c => simp only [invoke]; split <;> (try split) <;> simp [different]

/-- A provenance invariant over queues. It is preserved under every raw action. -/
def Authentic (s : State C) : Prop :=
  ∀ c message, message ∈ s.queues c → C.maySend message.sender c

theorem authentic_initial : Authentic C (initial C) := by simp [Authentic, initial]

theorem authentic_preserved (s : State C) (i : Fin n) (a : Action C)
    (safe : Authentic C s) : Authentic C (invoke C s i a).1 := by
  cases a with
  | idle => exact safe
  | malformed => exact safe
  | send c payload =>
    simp only [invoke]
    split
    · rename_i permission
      intro d message hm
      by_cases hd : d = c
      · subst d
        simp only [Function.update_self] at hm
        rcases List.mem_append.mp hm with old | new
        · exact safe c message old
        · have eq : message = ⟨i, payload⟩ := by simpa using new
          simpa [eq] using permission
      · have old : message ∈ s.queues d := by simpa [Function.update_of_ne hd] using hm
        exact safe d message old
    · exact safe
  | receive c =>
    simp only [invoke]
    split
    · split
      · exact safe
      · rename_i message tail head
        intro d m hm
        by_cases hd : d = c
        · subst d
          have ht : m ∈ tail := by simpa using hm
          exact safe c m (by rw [head]; exact List.mem_cons_of_mem _ ht)
        · exact safe d m (by simpa [Function.update_of_ne hd] using hm)
    · exact safe

/-- Single-port interleavings compile to the common arena. Local observations contain
    only the caller's reply. Controllers needing recall use private controller memory.
    The scheduler sees no payloads or queues in this default interface. -/
abbrev arena : Arena n where
  State := State C
  Event := Event C
  Action := fun _ => Action C
  EnvAction := Fin n
  PrivateType := fun _ => Unit
  View := fun _ => Reply C
  EnvView := Unit
  initial _ := PMF.pure (initial C)
  step s i a := PMF.pure (invoke C s i (a i))
  observe i h := (History.current h).replies i
  envObserve _ := ()

theorem arena_authentic (θ : (arena C).Types) (σ : (arena C).Profile)
    (η : (arena C).Environment) (time : ℕ) :
    ∀ h ∈ ((arena C).run θ σ η time).support, Authentic C (History.current h) := by
  apply Arena.run_invariant
  constructor
  · intro s hs
    have : s = initial C := (PMF.mem_support_pure_iff _ _).mp hs
    subst s; exact authentic_initial C
  · intro s t safe possible
    obtain ⟨i, a, events, h⟩ := possible
    have eq : (t, events) = invoke C s i (a i) := (PMF.mem_support_pure_iff _ _).mp h
    have state : t = (invoke C s i (a i)).1 := congrArg Prod.fst eq
    rw [state]
    exact authentic_preserved C s i (a i) safe
end Dovetail.Protocol.Network
