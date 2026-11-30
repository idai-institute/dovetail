import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! State-machine specification of the fixed-membership Ethereum ballot registry.
The model separates registry safety from the off-chain certificate policy. EVM
refinement is a further obligation; none of the theorems here assumes that the
Solidity source already implements this machine. -/

namespace Dovetail.Ethereum.Ballot

abbrev Word := Fin (2 ^ 256)
abbrev Address := Fin (2 ^ 160)
abbrev Choice := Fin 256
abbrev Participant := Fin 3

structure Config where
  specification : Word
  participants : Participant → Address
  choices : Nat

/-- Constructor checks, including the local EVM and Sepolia chain restriction. -/
def Config.Valid (c : Config) (chain : Nat) : Prop :=
  (chain = 31337 ∨ chain = 11155111) ∧ c.specification ≠ 0 ∧
  (∀ i, c.participants i ≠ 0) ∧ Function.Injective c.participants ∧
  2 ≤ c.choices ∧ c.choices ≤ 16

structure State where
  root : Word := 0
  choice : Choice := 0
  signed : Participant → Bool := fun _ => false

instance (c : Config) (chain : Nat) : Decidable (c.Valid chain) := by
  unfold Config.Valid Function.Injective
  infer_instance

/-- A successful constructor creates an empty registry after all checks pass. -/
def construct (c : Config) (chain : Nat) : Option State :=
  if c.Valid chain then some {} else none

/-- Initialization succeeds exactly for valid constructor parameters. -/
theorem initialize_valid (c : Config) (chain : Nat) :
    construct c chain = some {} ↔ c.Valid chain := by
  simp [construct]

structure Attestation where
  sender : Address
  root : Word
  choice : Choice
  value : Word := 0
  writable : Bool := true

inductive Event where
  | attested (sender : Address) (root : Word) (choice : Choice)
  | finalized (root : Word) (choice : Choice)
  deriving DecidableEq, Repr

/-- The Solidity getter derives finalization from all three stored flags. -/
def State.Finalized (s : State) : Prop := ∀ i, s.signed i = true

/-- A successful attestation must match any result already locked in storage. -/
def Accepts (c : Config) (s : State) (a : Attestation) : Prop :=
  a.value = 0 ∧ a.writable = true ∧
  (∃ i, c.participants i = a.sender) ∧ a.root ≠ 0 ∧ a.choice.val < c.choices ∧
  (s.root = 0 ∨ (s.root = a.root ∧ s.choice = a.choice))

instance (c : Config) (s : State) (a : Attestation) : Decidable (Accepts c s a) :=
  by unfold Accepts; infer_instance

instance (s : State) : Decidable s.Finalized :=
  by unfold State.Finalized; infer_instance

/-- The persistent state after an accepted call; every other flag is preserved. -/
def record (c : Config) (s : State) (a : Attestation) : State :=
  ⟨a.root, a.choice, fun i => s.signed i || decide (c.participants i = a.sender)⟩

/-- Rejected calls leave persistent storage unchanged. -/
def step (c : Config) (s : State) (a : Attestation) : State :=
  if Accepts c s a then record c s a else s

/-- Successful calls emit Attested, and only the first finalization emits Finalized. -/
def events (c : Config) (s : State) (a : Attestation) : List Event :=
  if Accepts c s a then
    [.attested a.sender a.root a.choice] ++
      if ¬ s.Finalized ∧ (record c s a).Finalized then [.finalized a.root a.choice] else []
  else []

/-- Execute arbitrary calls, including adversarial and rejected calls, in order. -/
def run (c : Config) : State → List Attestation → State
  | s, [] => s
  | s, a :: rest => run c (step c s a) rest

/-- A rejected call changes neither storage nor emitted events. -/
theorem rejected_unchanged (c : Config) (s : State) (a : Attestation)
    (h : ¬ Accepts c s a) : step c s a = s ∧ events c s a = [] := by
  simp [step, events, h]

/-- Every successful call authenticates its sender against the configured roster. -/
theorem accepted_member (c : Config) (s : State) (a : Attestation)
    (h : Accepts c s a) : ∃ i, c.participants i = a.sender := h.2.2.1

/-- A stored attestation flag can never be cleared. -/
theorem step_signed (c : Config) (s : State) (a : Attestation) (i : Participant)
    (h : s.signed i = true) : (step c s a).signed i = true := by
  by_cases accepted : Accepts c s a
  · simp [step, accepted, record, h]
  · simpa [step, accepted] using h

/-- Once the result is locked, all later calls preserve its root and choice. -/
theorem step_locked (c : Config) (s : State) (a : Attestation) (h : s.root ≠ 0) :
    (step c s a).root = s.root ∧ (step c s a).choice = s.choice := by
  by_cases accepted : Accepts c s a
  · have locked := accepted.2.2.2.2.2.resolve_left h
    simp [step, accepted, record, locked.1, locked.2]
  · simp [step, accepted]

/-- Every newly set flag has a successful call from that participant as its cause. -/
theorem step_new_signer (c : Config) (s : State) (a : Attestation) (i : Participant)
    (before : s.signed i = false) (after : (step c s a).signed i = true) :
    Accepts c s a ∧ c.participants i = a.sender := by
  by_cases accepted : Accepts c s a
  · exact ⟨accepted, by simpa [step, accepted, record, before] using after⟩
  · simp [step, accepted, before] at after

/-- A flag remains set across every finite sequence of calls. -/
theorem run_signed (c : Config) (s : State) (calls : List Attestation) (i : Participant)
    (h : s.signed i = true) : (run c s calls).signed i = true := by
  induction calls generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih _ (step_signed c s a i h)

/-- Arbitrary call sequences preserve a previously locked result. -/
theorem run_locked (c : Config) (s : State) (calls : List Attestation) (h : s.root ≠ 0) :
    (run c s calls).root = s.root ∧ (run c s calls).choice = s.choice := by
  induction calls generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    obtain ⟨hr, hc⟩ := step_locked c s a h
    obtain ⟨hr', hc'⟩ := ih _ (hr ▸ h)
    exact ⟨hr'.trans hr, hc'.trans hc⟩

/-- Finalization is permanent across all subsequent calls. -/
theorem run_finalized (c : Config) (s : State) (calls : List Attestation)
    (h : s.Finalized) : (run c s calls).Finalized :=
  fun i => run_signed c s calls i (h i)

/-- Any flag set from an empty registry has a matching, successful caller in the trace. -/
theorem signer_provenance (c : Config) (s : State) (calls : List Attestation) (i : Participant)
    (empty : s.signed i = false) (signed : (run c s calls).signed i = true) :
    ∃ a ∈ calls, c.participants i = a.sender ∧
      a.root = (run c s calls).root ∧ a.choice = (run c s calls).choice := by
  induction calls generalizing s with
  | nil => simp [run, empty] at signed
  | cons a rest ih =>
    by_cases first : (step c s a).signed i = true
    · obtain ⟨accepted, sender⟩ := step_new_signer c s a i empty first
      have nonzero : (step c s a).root ≠ 0 := by
        simpa [step, accepted, record] using accepted.2.2.2.1
      obtain ⟨hr, hc⟩ := run_locked c (step c s a) rest nonzero
      refine ⟨a, List.mem_cons_self, sender, ?_, ?_⟩
      · simpa [run, step, accepted, record] using hr.symm
      · simpa [run, step, accepted, record] using hc.symm
    · have unset : (step c s a).signed i = false := Bool.eq_false_iff.mpr first
      obtain ⟨witness, member, sender, hr, hc⟩ := ih _ unset signed
      exact ⟨witness, List.mem_cons_of_mem _ member, sender, hr, hc⟩

/-- Withholding any registered account prevents finalization from the empty state. -/
theorem withholding_prevents_finalization (c : Config) (calls : List Attestation) (i : Participant)
    (absent : ∀ a ∈ calls, a.sender ≠ c.participants i) : ¬ (run c {} calls).Finalized := by
  intro finalized
  obtain ⟨a, member, sender, _, _⟩ := signer_provenance c {} calls i rfl (finalized i)
  exact absent a member sender.symm

/-- A finalized registry result satisfies any policy enforced by one registered account.
The policy is an explicit behavioral premise about that account, not a claim
that the contract checks an off-chain certificate. -/
theorem finalized_policy (c : Config) (calls : List Attestation) (honest : Participant)
    (valid : Word → Choice → Prop)
    (policy : ∀ a ∈ calls, a.sender = c.participants honest → valid a.root a.choice)
    (finalized : (run c {} calls).Finalized) :
    valid (run c {} calls).root (run c {} calls).choice := by
  obtain ⟨a, member, sender, hr, hc⟩ := signer_provenance c {} calls honest rfl (finalized honest)
  rw [← hr, ← hc]
  exact policy a member sender.symm


/-- Three accepted, matching calls by the configured accounts finalize the registry.
This is state-machine progress; gas sufficiency and transaction inclusion are
separate execution and environmental obligations. -/
theorem cooperating_finalizes (c : Config) (root : Word) (choice : Choice)
    (nonzero : root ≠ 0) (inRange : choice.val < c.choices) :
    let call := fun i => Attestation.mk (c.participants i) root choice 0 true
    (run c {} [call 0, call 1, call 2]).Finalized := by
  dsimp only
  let call := fun i => Attestation.mk (c.participants i) root choice 0 true
  have first : Accepts c {} (call 0) :=
    ⟨rfl, rfl, ⟨0, rfl⟩, nonzero, inRange, Or.inl rfl⟩
  have second : Accepts c (record c {} (call 0)) (call 1) :=
    ⟨rfl, rfl, ⟨1, rfl⟩, nonzero, inRange, Or.inr ⟨rfl, rfl⟩⟩
  have third : Accepts c (record c (record c {} (call 0)) (call 1)) (call 2) :=
    ⟨rfl, rfl, ⟨2, rfl⟩, nonzero, inRange, Or.inr ⟨rfl, rfl⟩⟩
  change (run c {} [call 0, call 1, call 2]).Finalized
  simp only [run, step, first, second, third, ite_true]
  intro i
  fin_cases i <;> simp [record, call]

/-- No accepted call can change a stored result to a conflicting root. -/
theorem conflicting_root_rejected (c : Config) (s : State) (a : Attestation)
    (locked : s.root ≠ 0) (conflict : s.root ≠ a.root) : ¬ Accepts c s a := by
  intro h
  exact conflict ((h.2.2.2.2.2.resolve_left locked).1)

/-- Finalized is emitted exactly on a successful call that first completes the roster. -/
theorem finalized_event (c : Config) (s : State) (a : Attestation) :
    Event.finalized a.root a.choice ∈ events c s a ↔
      Accepts c s a ∧ ¬ s.Finalized ∧ (record c s a).Finalized := by
  by_cases accepted : Accepts c s a
  · simp [events, accepted]
  · simp [events, accepted]

end Dovetail.Ethereum.Ballot
