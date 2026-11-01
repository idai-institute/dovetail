import Dovetail.Institutions.ParticipatoryBudgeting.Allocation
import Dovetail.Protocol.Invariant

/-! Public allocation and settlement over a closed ballot profile. The substrate
is an atomic durable treasury with fixed project accounts. Restart is explicit
and preserves that durable state; arbitrary state corruption is not modeled. -/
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

theorem restart_preserves (s : State m) : E.handle .restart s = (s, ()) := rfl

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
end Dovetail.Institutions.ParticipatoryBudgeting
