import Dovetail.Properties.Histories
import Dovetail.Refinement

namespace Dovetail

/-- A change of clock includes a future-coverage obligation. It cannot hide an
    infinite concrete stall behind one abstract step. -/
structure ClockedRefinement {C A : Type} (project : C → A)
    (concrete : Trace C) (abstractRun : Trace A) where
  clock : ℕ → ℕ
  starts : clock 0 = 0
  monotone : Monotone clock
  no_skip : ∀ t, clock (t + 1) ≤ clock t + 1
  covers_future : ∀ t k, clock t ≤ k → ∃ u ≥ t, clock u = k
  correspondence : ∀ t, project (concrete t) = abstractRun (clock t)

namespace ClockedRefinement
variable {C A : Type} {project : C → A} {concrete : Trace C} {abstractRun : Trace A}
  (R : ClockedRefinement project concrete abstractRun)
include R

theorem safety {P : A → Prop} (h : Temporal.Always P abstractRun) :
    Temporal.Always (P ∘ project) concrete := by
  intro t
  change P (project (concrete t))
  rw [R.correspondence]
  exact h _

theorem liveness {P : A → Prop} (h : Temporal.Eventually P abstractRun) :
    Temporal.Eventually (P ∘ project) concrete := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨u, _, hu⟩ := R.covers_future 0 k (by simp [R.starts])
  refine ⟨u, ?_⟩
  change P (project (concrete u))
  rw [R.correspondence, hu]
  exact hk

theorem response {P Q : A → Prop} (h : Temporal.LeadsTo P Q abstractRun) :
    Temporal.LeadsTo (P ∘ project) (Q ∘ project) concrete := by
  intro t ht
  have hp : P (abstractRun (R.clock t)) := by
    rw [← R.correspondence]
    exact ht
  obtain ⟨k, htk, hk⟩ := h (R.clock t) hp
  obtain ⟨u, htu, hu⟩ := R.covers_future t k htk
  refine ⟨u, htu, ?_⟩
  change Q (project (concrete u))
  rw [R.correspondence, hu]
  exact hk
end ClockedRefinement

namespace Properties

/-- Timing is erased from linearization witnesses: a pending operation may be
    linearized before its concrete return, whose timestamp is not yet known. -/
structure SequentialCall (Id Client Input Output : Type) where
  id : Id
  client : Client
  input : Input
  output : Output

def eraseTiming {Id Client Input Output : Type}
    (d : Completed Id Client Input Output) : SequentialCall Id Client Input Output :=
  ⟨d.id, d.client, d.input, d.output⟩

structure ObservedHistory (Id Client Input Output : Type) where
  time : ℕ
  operations : List (Operation Id Client Input Output)

def ObservedHistory.Valid {Id Client Input Output : Type}
    (h : ObservedHistory Id Client Input Output) : Prop :=
  WellFormed h.operations ∧ ∀ o ∈ h.operations,
    o.invoked ≤ h.time ∧ ∀ t v, o.response = some (t, v) → t ≤ h.time

def HistoryExtends {Id Client Input Output : Type}
    (h k : ObservedHistory Id Client Input Output) : Prop :=
  h.Valid ∧ k.Valid ∧ h.time ≤ k.time ∧
  (h.operations.map Operation.id).IsPrefix (k.operations.map Operation.id) ∧
  (∀ o ∈ h.operations, ∃ p ∈ k.operations,
    o.id = p.id ∧ o.client = p.client ∧ o.input = p.input ∧ o.invoked = p.invoked ∧
    (∀ response, o.response = some response → p.response = some response) ∧
    (∀ t v, p.response = some (t, v) → t ≤ h.time → o.response = some (t, v))) ∧
  (∀ p ∈ k.operations, p.id ∉ h.operations.map Operation.id → h.time < p.invoked)

def IsLinearization {Id Client Input Output : Type}
    (legal : List (Client × Input × Output) → Prop)
    (h : ObservedHistory Id Client Input Output)
    (sequential : List (SequentialCall Id Client Input Output)) : Prop :=
  WellFormed h.operations ∧ ∃ c order,
    IsCompletion h.time h.operations c ∧ List.Perm order c ∧
    legal (order.map fun d => (d.client, d.input, d.output)) ∧
    RespectsRealTime c (order.map Completed.id) ∧ sequential = order.map eraseTiming

/-- One witness function serves the entire prefix-closed domain. Existentially
    selecting an unrelated order separately for each completed run is insufficient. -/
structure StrongLinearization {Id Client Input Output : Type}
    (domain : Set (ObservedHistory Id Client Input Output))
    (legal : List (Client × Input × Output) → Prop) where
  prefix_closed : ∀ h k, k ∈ domain → HistoryExtends h k → h ∈ domain
  choose : ObservedHistory Id Client Input Output → List (SequentialCall Id Client Input Output)
  correct : ∀ h ∈ domain, IsLinearization legal h (choose h)
  online : ∀ h k, h ∈ domain → k ∈ domain → HistoryExtends h k →
    (choose h).IsPrefix (choose k)

theorem StrongLinearization.linearizable {Id Client Input Output : Type}
    {domain : Set (ObservedHistory Id Client Input Output)}
    {legal : List (Client × Input × Output) → Prop}
    (L : StrongLinearization domain legal) {h : ObservedHistory Id Client Input Output}
    (hh : h ∈ domain) : Linearizable h.time legal h.operations := by
  obtain ⟨hw, c, order, hc, hp, hl, hr, _⟩ := L.correct h hh
  exact ⟨hw, c, order, hc, hp, hl, hr⟩

/-- Erasing internal events is online. CAS success events can be projected this
    way; legality and operation matching remain separate obligations. -/
theorem filterMap_online {Event Output : Type} (emit : Event → Option Output)
    {h k : List Event} (hk : h.IsPrefix k) :
    (h.filterMap emit).IsPrefix (k.filterMap emit) := by
  obtain ⟨suffix, rfl⟩ := hk
  exact ⟨suffix.filterMap emit, by simp⟩

/-- For implementations, witness selection must see the concrete execution prefix,
    including internal linearization events. Restricting the chooser to public
    invocation/response histories can exclude legitimate atomic implementations. -/
structure ExecutionStrongLinearization {Exec Id Client Input Output : Type}
    (domain : Set Exec) (prefixRelation : Exec → Exec → Prop)
    (observe : Exec → ObservedHistory Id Client Input Output)
    (legal : List (Client × Input × Output) → Prop) where
  prefix_closed : ∀ h k, k ∈ domain → prefixRelation h k → h ∈ domain
  observation_prefix : ∀ h k, h ∈ domain → k ∈ domain → prefixRelation h k →
    HistoryExtends (observe h) (observe k)
  choose : Exec → List (SequentialCall Id Client Input Output)
  correct : ∀ h ∈ domain, IsLinearization legal (observe h) (choose h)
  online : ∀ h k, h ∈ domain → k ∈ domain → prefixRelation h k → (choose h).IsPrefix (choose k)

theorem ExecutionStrongLinearization.linearizable {Exec Id Client Input Output : Type}
    {domain : Set Exec} {prefixRelation : Exec → Exec → Prop}
    {observe : Exec → ObservedHistory Id Client Input Output}
    {legal : List (Client × Input × Output) → Prop}
    (L : ExecutionStrongLinearization domain prefixRelation observe legal) {h : Exec} (hh : h ∈ domain) :
    Linearizable (observe h).time legal (observe h).operations := by
  obtain ⟨hw, c, order, hc, hp, hl, hr, _⟩ := L.correct h hh
  exact ⟨hw, c, order, hc, hp, hl, hr⟩

/-- Reusable rule for a verified linearization-point projection. Operation matching,
    return values and sequential legality remain explicit premises; online consistency
    follows once and for all from filtering a concrete event prefix. -/
def strongLinearization_of_events {Event Id Client Input Output : Type}
    (domain : Set (List Event))
    (observe : List Event → ObservedHistory Id Client Input Output)
    (legal : List (Client × Input × Output) → Prop)
    (emit : Event → Option (SequentialCall Id Client Input Output))
    (closed : ∀ h k, k ∈ domain → h.IsPrefix k → h ∈ domain)
    (views : ∀ h k, h ∈ domain → k ∈ domain → h.IsPrefix k → HistoryExtends (observe h) (observe k))
    (valid : ∀ h ∈ domain, IsLinearization legal (observe h) (h.filterMap emit)) :
    ExecutionStrongLinearization domain List.IsPrefix observe legal where
  prefix_closed := closed
  observation_prefix := views
  choose h := h.filterMap emit
  correct := valid
  online := fun _ _ _ _ hp => filterMap_online emit hp

end Properties
end Dovetail
