import Dovetail.Institutions.ParticipatoryBudgeting.Allocation
import Dovetail.Protocol.Invariant

/-! Public allocation and settlement over a closed ballot profile. The substrate
is an atomic durable treasury with fixed project accounts. The `restart` request
is a no-op by definition and is not a recovery result. Crash recovery is modeled
separately at the end of this file by a durable payment journal whose writes can
be interrupted between any two steps; each single write is atomic, and torn
writes or arbitrary state corruption are not modeled. -/
namespace Dovetail.Institutions.ParticipatoryBudgeting
open scoped BigOperators
open Dovetail.Protocol

structure State (m : ℕ) where
  outcome : Option (Projects m)
  paid : Projects m
  cash : ℕ
  credit : Fin m → ℕ

inductive Request (m : ℕ) where
  | finalize
  | pay (project : Fin m)
  | status
  | restart
  deriving DecidableEq

abbrev api (m : ℕ) : Interface where
  Call := Request m
  Reply
    | .finalize => Projects m
    | .pay _ => Bool
    | .status => Option (Projects m) × ℕ
    | .restart => Unit

namespace Election
variable {n m : ℕ} (E : Election n m)

def initial : State m := ⟨none, ∅, E.budget, fun _ => 0⟩
def selected (s : State m) : Projects m := s.outcome.getD ∅

def pay (p : Fin m) (s : State m) : State m × Bool :=
  if p ∈ selected s ∧ p ∉ s.paid ∧ E.cost p ≤ s.cash then
    ({ s with
        paid := insert p s.paid
        cash := s.cash - E.cost p
        credit := Function.update s.credit p (s.credit p + E.cost p) }, true)
  else (s, false)

def handle (c : Request m) (s : State m) : State m × (api m).Reply c :=
  match c with
  | .finalize => match s.outcome with
    | none => ({s with outcome := some E.allocate}, E.allocate)
    | some W => (s, W)
  | .pay p => E.pay p s
  | .status => (s, (s.outcome, s.cash))
  | .restart => (s, ())

noncomputable abbrev service : Service (api m) := Service.deterministic E.initial E.handle

/-- Credits and cash are independent state fields, updated by actual transfers.
The invariant links them to the unique paid-project ledger. -/
def Valid (s : State m) : Prop :=
  (s.outcome = none ∨ s.outcome = some E.allocate) ∧
  s.paid ⊆ selected s ∧ s.cash + E.expense s.paid = E.budget ∧
  ∀ p, s.credit p = if p ∈ s.paid then E.cost p else 0

theorem initial_valid : E.Valid E.initial := by simp [Valid, initial, selected]

theorem pay_valid (p : Fin m) (s : State m) (h : E.Valid s) : E.Valid (E.pay p s).1 := by
  unfold pay
  split
  · rename_i allowed
    rcases allowed with ⟨chosen, fresh, funds⟩
    refine ⟨h.1, ?_, ?_, ?_⟩
    · exact Finset.insert_subset chosen h.2.1
    · have expenses : E.expense (insert p s.paid) = E.cost p + E.expense s.paid := by
        simp [expense, fresh]
      change s.cash - E.cost p + E.expense (insert p s.paid) = E.budget
      rw [expenses]
      have account := h.2.2.1
      omega
    · intro q
      by_cases same : q = p
      · subst q
        simp [Function.update, h.2.2.2 p, fresh]
      · simp [Function.update, same, h.2.2.2 q]
  · exact h

theorem handle_valid (c : Request m) (s : State m) (h : E.Valid s) : E.Valid (E.handle c s).1 := by
  cases c with
  | pay p => exact E.pay_valid p s h
  | status => exact h
  | restart => exact h
  | finalize =>
      cases ho : s.outcome with
      | some W => simpa [handle, ho] using h
      | none =>
          have paid : s.paid = ∅ := Finset.subset_empty.mp (by simpa [selected, ho] using h.2.1)
          simp only [handle, ho]
          exact ⟨Or.inr rfl, by simp [paid], h.2.2.1, h.2.2.2⟩

theorem pay_outcome (p : Fin m) (s : State m) : (E.pay p s).1.outcome = s.outcome := by
  unfold pay; split <;> rfl

theorem pay_remembers (p : Fin m) (s : State m) : s.paid ⊆ (E.pay p s).1.paid := by
  unfold pay; split
  · exact Finset.subset_insert p s.paid
  · exact Finset.Subset.refl _

theorem handle_remembers (c : Request m) (s : State m) : s.paid ⊆ (E.handle c s).1.paid := by
  cases c with
  | pay p => exact E.pay_remembers p s
  | status => exact Finset.Subset.refl _
  | restart => exact Finset.Subset.refl _
  | finalize => cases ho : s.outcome <;> simp [handle, ho]

theorem handle_final (c : Request m) (s : State m) (W : Projects m)
    (h : s.outcome = some W) : (E.handle c s).1.outcome = some W := by
  cases c with
  | pay p => exact (E.pay_outcome p s).trans h
  | status => exact h
  | restart => exact h
  | finalize => simp [handle, h]

theorem replay_rejected (p : Fin m) (s : State m) (paid : p ∈ s.paid) :
    E.pay p s = (s, false) := by simp [pay, paid]

theorem unselected_rejected (p : Fin m) (s : State m) (absent : p ∉ selected s) :
    E.pay p s = (s, false) := by simp [pay, absent]

/-- `restart` is the identity request by the definition of `handle`. This is a
fact about the interface, not a recovery guarantee: see `operate_valid`,
`operate_refines` and `payment_completes` for crash schedules. -/
theorem restart_preserves (s : State m) : E.handle .restart s = (s, ()) := rfl

/-- An eligible, unpaid project with sufficient cash is recorded as paid after its payment. -/
theorem pay_records (p : Fin m) (s : State m)
    (allowed : p ∈ selected s ∧ p ∉ s.paid ∧ E.cost p ≤ s.cash) :
    p ∈ (E.pay p s).1.paid := by
  unfold pay
  rw [if_pos allowed]
  exact Finset.mem_insert_self p s.paid

/-- A request failing the payment preconditions leaves the ledger unchanged and reports rejection. -/
theorem pay_denied (p : Fin m) (s : State m)
    (denied : ¬ (p ∈ selected s ∧ p ∉ s.paid ∧ E.cost p ≤ s.cash)) :
    E.pay p s = (s, false) := by
  unfold pay
  rw [if_neg denied]

/-- Applying the same payment twice changes the ledger exactly as applying it
once. This is what makes replaying a journal entry after a crash safe. -/
theorem pay_idempotent (p : Fin m) (s : State m) :
    (E.pay p (E.pay p s).1).1 = (E.pay p s).1 := by
  by_cases allowed : p ∈ selected s ∧ p ∉ s.paid ∧ E.cost p ≤ s.cash
  · have rejected := E.replay_rejected p (E.pay p s).1 (E.pay_records p s allowed)
    have projected := congrArg Prod.fst rejected
    exact projected
  · have unchanged : (E.pay p s).1 = s := congrArg Prod.fst (E.pay_denied p s allowed)
    rw [unchanged]
    exact unchanged

/-- The service theorem covers arbitrary branching and private random choices. -/
theorem every_client_valid {X : Type} (client : Program (api m) X) :
    ∀ out ∈ (client.run E.service).support, E.Valid out.1 := by
  apply Program.run_invariant E.service E.Valid
  · intro s hs
    have eq : s = E.initial := by simpa [service, Service.deterministic] using hs
    simpa [eq] using E.initial_valid
  · intro c s hs out ho
    have eq : out = E.handle c s := by simpa [service, Service.deterministic] using ho
    simpa [eq] using E.handle_valid c s hs

theorem every_client_remembers {X : Type} (client : Program (api m) X) (s : State m) :
    ∀ out ∈ (client.eval E.service s).support, s.paid ⊆ out.1.paid := by
  apply Program.eval_invariant E.service (fun t => s.paid ⊆ t.paid) _ client s (Finset.Subset.refl _)
  intro c t ht out ho
  have eq : out = E.handle c t := by simpa [service, Service.deterministic] using ho
  rw [eq]
  exact ht.trans (E.handle_remembers c t)

theorem every_client_final {X : Type} (client : Program (api m) X) (s : State m)
    (W : Projects m) (final : s.outcome = some W) :
    ∀ out ∈ (client.eval E.service s).support, out.1.outcome = some W := by
  apply Program.eval_invariant E.service (fun t => t.outcome = some W) _ client s final
  intro c t ht out ho
  have eq : out = E.handle c t := by simpa [service, Service.deterministic] using ho
  rw [eq]
  exact E.handle_final c t W ht

theorem ledger_conservation (s : State m) (h : E.Valid s) :
    s.cash + ∑ p, s.credit p = E.budget := by
  have credits : (∑ p, s.credit p) = E.expense s.paid := by
    simp_rw [h.2.2.2]
    simp [expense, Finset.sum_ite_mem]
  rw [credits]
  exact h.2.2.1

theorem every_client_conserves {X : Type} (client : Program (api m) X) :
    ∀ out ∈ (client.run E.service).support, out.1.cash + ∑ p, out.1.credit p = E.budget := by
  intro out ho
  exact E.ledger_conservation out.1 (E.every_client_valid client out ho)

theorem every_finalized_allocation {X : Type} (population : 0 < n)
    (client : Program (api m) X) (out : State m × X)
    (possible : out ∈ (client.run E.service).support) (W : Projects m)
    (final : out.1.outcome = some W) : E.Meets W := by
  have valid := E.every_client_valid client out possible
  rcases valid.1 with no | yes
  · rw [no] at final; contradiction
  · have eq : E.allocate = W := Option.some.inj (yes.symm.trans final)
    rw [← eq]
    exact E.allocation_meets population

end Election

/-! ### Crash recovery

The treasury node keeps the ledger and a one-slot payment journal on durable
storage. Paying a project takes three separate durable writes: record the intent
in the journal, apply the payment to the ledger, clear the journal. A crash may
fall between any two writes; recovery replays the journal entry and clears it.
Schedules are arbitrary lists of these steps, including repeated crashes.
`Step.crash` abstracts a crash followed by a completed recovery; the interval
between replay and journal clear can be represented by `execute` followed by
another crash. Each ledger or journal write is atomic. Offline time, torn writes
and eventual delivery of a payment request are not modeled. -/

structure Node (m : ℕ) where
  ledger : State m
  journal : Option (Fin m)

inductive Step (m : ℕ) where
  | intend (project : Fin m)
  | execute
  | acknowledge
  | crash
  deriving DecidableEq

namespace Election
variable {n m : ℕ} (E : Election n m)

/-- Recovery after a crash: replay the journal entry, then clear it. -/
def recover (node : Node m) : Node m :=
  match node.journal with
  | some p => ⟨(E.pay p node.ledger).1, none⟩
  | none => node

def step (node : Node m) : Step m → Node m
  | .intend p => ⟨node.ledger, some p⟩
  | .execute =>
      match node.journal with
      | some p => ⟨(E.pay p node.ledger).1, node.journal⟩
      | none => node
  | .acknowledge => ⟨node.ledger, none⟩
  | .crash => E.recover node

def operate (node : Node m) (steps : List (Step m)) : Node m := steps.foldl E.step node

/-- The atomic treasury applied to a list of payment requests. -/
def applyPayments (s : State m) (payments : List (Fin m)) : State m :=
  payments.foldl (fun t p => (E.pay p t).1) s

/-- Replaying the durable journal preserves the treasury ledger invariant. -/
theorem recover_valid (node : Node m) (h : E.Valid node.ledger) :
    E.Valid (E.recover node).ledger := by
  obtain ⟨ledger, journal⟩ := node
  cases journal with
  | none => exact h
  | some p => exact E.pay_valid p ledger h

/-- Each modeled journal, ledger, acknowledgment or crash/recovery step preserves a valid ledger. -/
theorem step_valid (node : Node m) (c : Step m) (h : E.Valid node.ledger) :
    E.Valid (E.step node c).ledger := by
  cases c with
  | intend p => exact h
  | acknowledge => exact h
  | crash => exact E.recover_valid node h
  | execute =>
      obtain ⟨ledger, journal⟩ := node
      cases journal with
      | none => exact h
      | some p => exact E.pay_valid p ledger h

/-- The ledger invariant survives every schedule of writes and crashes. -/
theorem operate_valid (node : Node m) (steps : List (Step m)) (h : E.Valid node.ledger) :
    E.Valid (E.operate node steps).ledger := by
  induction steps generalizing node with
  | nil => exact h
  | cons c rest ih => exact ih (E.step node c) (E.step_valid node c h)

/-- Every modeled crash schedule preserves the total of treasury cash and project credits. -/
theorem operate_conserves (node : Node m) (steps : List (Step m)) (h : E.Valid node.ledger) :
    (E.operate node steps).ledger.cash + ∑ p, (E.operate node steps).ledger.credit p =
      E.budget :=
  E.ledger_conservation _ (E.operate_valid node steps h)

/-- Each node step has the ledger effect of some sequence of atomic payment attempts. -/
theorem step_refines (node : Node m) (c : Step m) :
    ∃ payments, (E.step node c).ledger = E.applyPayments node.ledger payments := by
  obtain ⟨ledger, journal⟩ := node
  cases c with
  | intend p => exact ⟨[], rfl⟩
  | acknowledge => exact ⟨[], rfl⟩
  | execute =>
      cases journal with
      | none => exact ⟨[], rfl⟩
      | some p => exact ⟨[p], rfl⟩
  | crash =>
      cases journal with
      | none => exact ⟨[], rfl⟩
      | some p => exact ⟨[p], rfl⟩

/-- Applying two sequences of atomic payment attempts equals applying their concatenation. -/
theorem applyPayments_append (s : State m) (earlier later : List (Fin m)) :
    E.applyPayments (E.applyPayments s earlier) later = E.applyPayments s (earlier ++ later) := by
  unfold applyPayments
  rw [List.foldl_append]

/-- Every crash schedule leaves a ledger that the atomic treasury reaches by
some sequence of payment requests: interruption adds no behaviour. -/
theorem operate_refines (node : Node m) (steps : List (Step m)) :
    ∃ payments, (E.operate node steps).ledger = E.applyPayments node.ledger payments := by
  induction steps generalizing node with
  | nil => exact ⟨[], rfl⟩
  | cons c rest ih =>
      obtain ⟨earlier, hearlier⟩ := E.step_refines node c
      obtain ⟨later, hlater⟩ := ih (E.step node c)
      refine ⟨earlier ++ later, ?_⟩
      calc (E.operate node (c :: rest)).ledger
          = E.applyPayments (E.step node c).ledger later := hlater
        _ = E.applyPayments (E.applyPayments node.ledger earlier) later := by rw [hearlier]
        _ = E.applyPayments node.ledger (earlier ++ later) := E.applyPayments_append _ earlier later

/-- The node is at most part-way through paying `p` from ledger `s`. -/
def Within (p : Fin m) (s : State m) (node : Node m) : Prop :=
  (node.ledger = s ∨ node.ledger = (E.pay p s).1) ∧
    (node.journal = none ∨ node.journal = some p)

/-- A step concerning only one project preserves the untouched-or-once-attempted ledger boundary. -/
theorem step_within (p : Fin m) (s : State m) (node : Node m) (c : Step m)
    (sameProject : ∀ q, c = Step.intend q → q = p) (h : E.Within p s node) :
    E.Within p s (E.step node c) := by
  obtain ⟨ledger, journal⟩ := node
  have hl : ledger = s ∨ ledger = (E.pay p s).1 := h.1
  have hj : journal = none ∨ journal = some p := h.2
  cases c with
  | intend q => exact ⟨hl, Or.inr (congrArg some (sameProject q rfl))⟩
  | acknowledge => exact ⟨hl, Or.inl rfl⟩
  | execute =>
      rcases hj with rfl | rfl
      · exact ⟨hl, Or.inl rfl⟩
      · refine ⟨?_, Or.inr rfl⟩
        rcases hl with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inr (E.pay_idempotent p s)
  | crash =>
      rcases hj with rfl | rfl
      · exact ⟨hl, Or.inl rfl⟩
      · refine ⟨?_, Or.inl rfl⟩
        rcases hl with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inr (E.pay_idempotent p s)

/-- Every schedule concerning one project stays within the untouched-or-once-attempted ledger boundary. -/
theorem operate_within (p : Fin m) (s : State m) (steps : List (Step m)) :
    ∀ node : Node m, (∀ c ∈ steps, ∀ q, c = Step.intend q → q = p) →
      E.Within p s node → E.Within p s (E.operate node steps) := by
  induction steps with
  | nil =>
      intro node _ h
      exact h
  | cons c rest ih =>
      intro node sameProject h
      exact ih (E.step node c)
        (fun d member => sameProject d (List.mem_cons.mpr (Or.inr member)))
        (E.step_within p s node c (sameProject c (List.mem_cons.mpr (Or.inl rfl))) h)

/-- Under every schedule of journal writes, ledger writes, acknowledgements and
crashes that concerns only project `p`, the ledger is untouched or holds exactly
one application of the payment. No schedule applies it twice. -/
theorem payment_at_most_once (p : Fin m) (s : State m) (steps : List (Step m))
    (sameProject : ∀ c ∈ steps, ∀ q, c = Step.intend q → q = p) :
    (E.operate ⟨s, none⟩ steps).ledger = s ∨
      (E.operate ⟨s, none⟩ steps).ledger = (E.pay p s).1 :=
  (E.operate_within p s steps ⟨s, none⟩ sameProject ⟨Or.inl rfl, Or.inl rfl⟩).1

/-- After any such interrupted schedule, one further journal write and ledger
write have the same ledger effect as one payment attempt. A rejected attempt
leaves the ledger unchanged; successful payment still requires eligibility and
sufficient funds. -/
theorem payment_completes (p : Fin m) (s : State m) (steps : List (Step m))
    (sameProject : ∀ c ∈ steps, ∀ q, c = Step.intend q → q = p) :
    (E.operate ⟨s, none⟩ (steps ++ [Step.intend p, Step.execute])).ledger = (E.pay p s).1 := by
  have reached := E.payment_at_most_once p s steps sameProject
  have appended : E.operate ⟨s, none⟩ (steps ++ [Step.intend p, Step.execute]) =
      E.operate (E.operate ⟨s, none⟩ steps) [Step.intend p, Step.execute] := by
    unfold operate
    rw [List.foldl_append]
  rw [appended]
  show (E.pay p (E.operate ⟨s, none⟩ steps).ledger).1 = (E.pay p s).1
  rcases reached with untouched | once
  · rw [untouched]
  · rw [once]
    exact E.pay_idempotent p s

end Election
end Dovetail.Institutions.ParticipatoryBudgeting
