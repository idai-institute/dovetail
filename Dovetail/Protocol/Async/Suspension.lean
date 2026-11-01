import Dovetail.Protocol.Async.Execution

/-! Crash/restart as suspension of computation with durable state. Recovery does
not reset protocol memory. Safety holds through arbitrary crashes. Liveness
requires eventual availability plus fairness of enabled, available tasks. -/
namespace Dovetail.Protocol.Async.Suspension
variable {State Action Node : Type} [DecidableEq Node]

structure Machine (State Node : Type) where
  durable : State
  stopped : Finset Node

inductive Command (Node Action : Type) where
  | crash (node : Node) | restart (node : Node) | task (action : Action)

def available (owner : Action → Option Node) (s : Machine State Node) (a : Action) : Prop :=
  ∀ node, owner a = some node → node ∉ s.stopped

instance (owner : Action → Option Node) (s : Machine State Node) (a : Action) : Decidable (available owner s a) := by
  unfold available
  cases h : owner a with
  | none => simp; infer_instance
  | some i => simp; infer_instance

def transition (step : State → Action → State) (owner : Action → Option Node)
    (s : Machine State Node) : Command Node Action → Machine State Node
  | .crash i => {s with stopped := insert i s.stopped}
  | .restart i => {s with stopped := s.stopped.erase i}
  | .task a => if available owner s a then {s with durable := step s.durable a} else s

abbrev initial (start : State) : Machine State Node := ⟨start, ∅⟩

abbrev Run (start : State) (step : State → Action → State) (owner : Action → Option Node) :=
  Execution (initial start) (transition step owner)

variable {start : State} {step : State → Action → State} {owner : Action → Option Node}

def projectedAction (idle : Action) (s : Machine State Node) : Command Node Action → Action
  | .task a => if available owner s a then a else idle
  | _ => idle

def project (idle : Action) (idle_step : ∀ s, step s idle = s) (run : Run start step owner) : Execution start step where
  state t := (run.state t).durable
  action t := projectedAction (owner := owner) idle (run.state t) (run.action t)
  initial_eq := congrArg Machine.durable run.initial_eq
  step_eq t := by
    rw [run.step_eq]
    cases run.action t <;> simp only [transition, projectedAction]
    · exact (idle_step _).symm
    · exact (idle_step _).symm
    · split <;> simp_all [idle_step]

def Enabled (enabled : State → Action → Prop) (s : Machine State Node) : Command Node Action → Prop
  | .task a => available owner s a ∧ enabled s.durable a
  | _ => False

/-- The availability premise concerns runnable tasks, not successful delivery
or decisions. Finite downtime may be arbitrarily long. -/
theorem fair_project (enabled : State → Action → Prop) (idle : Action) (idle_step : ∀ s, step s idle = s)
    (run : Run start step owner) (fair : run.WeakFair (Enabled (owner := owner) enabled))
    (recovered : ∃ cutoff, ∀ t, cutoff ≤ t → ∀ a, enabled (run.state t).durable a → available owner (run.state t) a) :
    (project idle idle_step run).WeakFair enabled := by
  intro a t continuous
  obtain ⟨cutoff, up⟩ := recovered
  obtain ⟨u, late, taken⟩ := fair (.task a) (max t cutoff) (fun u hu =>
    ⟨up u (le_trans (le_max_right _ _) hu) a (continuous u (le_trans (le_max_left _ _) hu)),
      continuous u (le_trans (le_max_left _ _) hu)⟩)
  have ht : t ≤ u := le_trans (le_max_left _ _) late
  refine ⟨u, ht, ?_⟩
  simp [project, taken, projectedAction, up u (le_trans (le_max_right _ _) late) a (continuous u ht)]

theorem restart_preserves (step : State → Action → State) (owner : Action → Option Node)
    (s : Machine State Node) (i : Node) :
    (transition step owner s (.restart i)).durable = s.durable := rfl
end Dovetail.Protocol.Async.Suspension
