import Dovetail.Protocol.Language

/-! A teaching example: atomic transfers between two fixed accounts.
    Request keys identify successful transfers; a duplicate has no further effect.
    This models a trusted atomic ledger, not authentication, crashes or a network.
    Check with: lake env lean docs/examples/RetryPayment.lean -/
noncomputable section
namespace Dovetail.Documentation.RetryPayment
open Dovetail.Protocol

-- ANCHOR: types
structure State where
  payer : Nat
  payee : Nat
  seen : Finset Nat

inductive Request where
  | pay (key amount : Nat)
  | balances

abbrev api : Interface where
  Call := Request
  Reply
    | .pay _ _ => Bool
    | .balances => Nat × Nat
-- END: types

-- ANCHOR: transfer
def transfer (key amount : Nat) (s : State) : State × Bool :=
  if key ∈ s.seen then (s, false)
  else if amount ≤ s.payer then
    (⟨s.payer - amount, s.payee + amount,
      insert key s.seen⟩, true)
  else (s, false)
-- END: transfer

-- ANCHOR: service
def handle (c : Request) (s : State) : State × api.Reply c :=
  match c with
  | .pay key amount => transfer key amount s
  | .balances => (s, (s.payer, s.payee))

abbrev service (funds : Nat) : Service api where
  State := State
  initial := PMF.pure ⟨funds, 0, ∅⟩
  invoke c s := PMF.pure (handle c s)
-- END: service

-- ANCHOR: client
-- ANCHOR: retry-program
def retry (key amount : Nat) : Program api (Nat × Nat) :=
  .call (.pay key amount) fun _ =>
  .call (.pay key amount) fun _ =>
  .call .balances fun reply => .pure reply
-- END: retry-program

-- ANCHOR: retry-result
theorem retry_balances :
    ((retry 7 3).run (service 10)).map Prod.snd =
      PMF.pure (7, 3) := by
  simp [retry, Program.run, Program.eval, service, handle, transfer,
    PMF.pure_map]
-- END: retry-result
-- END: client

-- ANCHOR: property
def total (s : State) : Nat := s.payer + s.payee

def Conserves {X : Type} (p : Program api X) : Prop :=
  ∀ (funds : Nat) (s : State),
    ∀ out ∈ (p.eval (service funds) s).support,
      total out.1 = total s
-- END: property

-- ANCHOR: transfer-proof
theorem transfer_conserves (key amount : Nat) (s : State) :
    total (transfer key amount s).1 = total s := by
  by_cases duplicate : key ∈ s.seen
  · simp [transfer, duplicate]
  · by_cases enough : amount ≤ s.payer
    · simp only [transfer, if_neg duplicate, if_pos enough, total]
      omega
    · simp [transfer, duplicate, enough]
-- END: transfer-proof

-- ANCHOR: handle-proof
theorem handle_conserves (c : Request) (s : State) :
    total (handle c s).1 = total s := by
  cases c with
  | pay key amount => exact transfer_conserves key amount s
  | balances => rfl
-- END: handle-proof

-- ANCHOR: client-proof
theorem every_client_conserves {X : Type} (p : Program api X) :
    Conserves p := by
  intro funds
  induction p with
  | pure x =>
      intro s out h
      have eq : out = (s, x) := by simpa [Program.eval] using h
      simp [eq]
  | call c next ih =>
      intro s out h
      have tail := ih (handle c s).2 (handle c s).1 out
        (by simpa [Program.eval, service] using h)
      exact tail.trans (handle_conserves c s)
  | sample count law next ih =>
      intro s out h
      obtain ⟨z, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih z s out hz
-- END: client-proof

-- ANCHOR: run-proof
theorem run_conserves {X : Type} (p : Program api X) (funds : Nat) :
    ∀ out ∈ (p.run (service funds)).support,
      total out.1 = funds := by
  simpa [Program.run, service, total] using
    every_client_conserves p funds ⟨funds, 0, ∅⟩
-- END: run-proof

-- ANCHOR: replay-proof
theorem replay_ignored (s : State) (key amount : Nat)
    (recorded : key ∈ s.seen) :
    transfer key amount s = (s, false) := by
  simp [transfer, recorded]

theorem transfer_idempotent (s : State) (key amount : Nat) :
    let s' := (transfer key amount s).1
    (transfer key amount s').1 = s' := by
  by_cases duplicate : key ∈ s.seen
  · simp [transfer, duplicate]
  · by_cases enough : amount ≤ s.payer
    · simp [transfer, duplicate, enough]
    · simp [transfer, duplicate, enough]
-- END: replay-proof

/-- Calls never forget successful request keys. A recorded key remains protected
    even when other requests occur between a successful transfer and a retry. -/
theorem handle_remembers (c : Request) (s : State) :
    s.seen ⊆ (handle c s).1.seen := by
  cases c with
  | pay key amount =>
      by_cases duplicate : key ∈ s.seen
      · simp [handle, transfer, duplicate]
      · by_cases enough : amount ≤ s.payer
        · simp [handle, transfer, duplicate, enough]
        · simp [handle, transfer, duplicate, enough]
  | balances => exact Finset.Subset.refl _

theorem every_client_remembers {X : Type} (p : Program api X)
    (funds : Nat) (s : State) :
    ∀ out ∈ (p.eval (service funds) s).support,
      s.seen ⊆ out.1.seen := by
  induction p generalizing s with
  | pure x =>
      intro out h
      have eq : out = (s, x) := by simpa [Program.eval] using h
      simp [eq]
  | call c next ih =>
      intro out h
      have tail := ih (handle c s).2 (handle c s).1 out
        (by simpa [Program.eval, service] using h)
      exact (handle_remembers c s).trans tail
  | sample count law next ih =>
      intro out h
      obtain ⟨z, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih z s out hz

-- ANCHOR: delayed-replay
theorem delayed_replay_ignored {X : Type} (p : Program api X)
    (funds : Nat) (s : State) (key amount : Nat)
    (recorded : key ∈ s.seen)
    (out : State × X) (possible : out ∈ (p.eval (service funds) s).support) :
    transfer key amount out.1 = (out.1, false) :=
  replay_ignored out.1 key amount
    (every_client_remembers p funds s out possible recorded)
-- END: delayed-replay

#print axioms retry_balances
#print axioms every_client_conserves
#print axioms run_conserves
#print axioms transfer_idempotent
#print axioms delayed_replay_ignored
end Dovetail.Documentation.RetryPayment
