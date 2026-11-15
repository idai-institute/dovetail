import Dovetail.Protocol.AdaptiveThreat

/-! Decision-event histories over the actual adaptive runtime. Recording does not
change the physical execution or give the attacker any additional observations.
Corruption is admitted before a round's actions: decisions from that transition
are tagged using the successor world's corruption set. -/
noncomputable section
namespace Dovetail.Protocol.Adaptive.Machine
variable {n : ℕ} (M : Machine n)

structure DecisionEvent (M : Machine n) (Value : Type) where
  player : Fin n
  value : Value
  honest : Prop

abbrev Recorded (Memory Value : Type) := M.World Memory × List (M.DecisionEvent Value)

def recordStep {Memory Value : Type}
    (emitted : M.State → M.State → List (Fin n × Value))
    (old : M.Recorded Memory Value) (w : M.World Memory) : M.Recorded Memory Value :=
  (w, old.2 ++ (emitted old.1.state w.state).map
    (fun e => ⟨e.1, e.2, e.1 ∉ w.corrupted⟩))

/-- `emitted` identifies actual decision events, not arbitrary current-state
contents. Initial decisions are supplied separately and tagged at initialization. -/
def runRecorded {Memory Value : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (input : M.Input)
    (initialDecisions : M.State → List (Fin n × Value))
    (emitted : M.State → M.State → List (Fin n × Value)) : ℕ → PMF (M.Recorded Memory Value)
  | 0 => (M.startWorld T attack input).map fun w =>
      (w, (initialDecisions w.state).map fun e => ⟨e.1, e.2, e.1 ∉ w.corrupted⟩)
  | t + 1 => (runRecorded T attack environment input initialDecisions emitted t).bind
      fun old => (M.next T attack environment old.1).map (M.recordStep emitted old)

theorem runRecorded_project {Memory Value : Type} (T : M.Context) (attack : M.Policy Memory)
    (environment : M.Environment) (input : M.Input)
    (initialDecisions : M.State → List (Fin n × Value))
    (emitted : M.State → M.State → List (Fin n × Value)) (time : ℕ) :
    (M.runRecorded T attack environment input initialDecisions emitted time).map Prod.fst =
      M.run T attack environment input time := by
  induction time with
  | zero =>
    simp only [runRecorded, run, PMF.map_comp]
    exact PMF.map_id _
  | succ time ih =>
    simp only [runRecorded, run, PMF.map_bind, PMF.map_comp]
    change ((M.runRecorded T attack environment input initialDecisions emitted time).bind
      fun old => (M.next T attack environment old.1).map id) = _
    simp only [PMF.map_id]
    simpa only [PMF.bind_map, recordStep, Function.comp_def, PMF.map_id] using
      congrArg (fun law => law.bind (M.next T attack environment)) ih

/-- Strong adaptive safety: later corruption does not erase a formerly honest
decision. This is stronger than agreement only among forever-correct processes. -/
def HonestAtDecisionAgreement {Value : Type} (events : List (M.DecisionEvent Value)) : Prop :=
  ∀ a ∈ events, ∀ b ∈ events, a.honest → b.honest → a.value = b.value

/-- On a complete execution `correct` means identities that are never corrupted.
For a finite prefix, use the final corruption set and call it prefix agreement. -/
def CorrectProcessAgreement {Value : Type} (correct : Set (Fin n))
    (events : List (M.DecisionEvent Value)) : Prop :=
  ∀ a ∈ events, ∀ b ∈ events, a.player ∈ correct → b.player ∈ correct → a.value = b.value

theorem honestAtDecision_correct {Value : Type} {events : List (M.DecisionEvent Value)}
    {correct : Set (Fin n)} (h : M.HonestAtDecisionAgreement events)
    (honest : ∀ e ∈ events, e.player ∈ correct → e.honest) :
    M.CorrectProcessAgreement correct events := by
  intro a ha b hb ca cb
  exact h a ha b hb (honest a ha ca) (honest b hb cb)

namespace Request
variable {M} (R : M.Request)
def HistorySafety {Value : Type} (initialDecisions : M.State → List (Fin n × Value))
    (emitted : M.State → M.State → List (Fin n × Value))
    (property : List (M.DecisionEvent Value) → Prop) : Prop :=
  ∀ input ∈ R.inputs, ∀ environment ∈ R.environments,
    ∀ (Memory : Type) (attack : M.Policy Memory), ∀ time,
      ∀ w ∈ (M.runRecorded R.toContext attack environment input initialDecisions emitted time).support,
        property w.2
end Request
end Dovetail.Protocol.Adaptive.Machine
