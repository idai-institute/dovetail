import Dovetail.Consensus.ReliableBroadcast.Programs
import Dovetail.Consensus.ReliableBroadcast.Fairness
import Dovetail.Protocol.Assumptions

/-! Size- and payload-polymorphic contracts for raw observations. Initialization,
network conformance and honest handler conformance are separately bannable.
The local handler equation is proved from actual Process evaluation in Programs;
these premises connect an external trace to that implementation, not assume a
quorum, an agreement property, or a liveness conclusion. -/
namespace Dovetail.Consensus.ReliableBroadcast.Contracts
open Verification
variable {n : ℕ} {Value : Type} [DecidableEq Value]

structure Subject (n : ℕ) (Value : Type) where
  config : Config n Value
  state : ℕ → State n Value
  action : ℕ → Action n Value

def isLocal : Action n Value → Bool
  | .start | .echo _ _ | .ready _ _ | .deliver _ _ => true
  | _ => false

def initialized (s : Subject n Value) : Prop := s.state 0 = initial

def networkConforms (s : Subject n Value) : Prop := ∀ t, isLocal (s.action t) = false →
  s.state (t + 1) = step s.config (s.state t) (s.action t)

def processorsConform (s : Subject n Value) : Prop := ∀ t, isLocal (s.action t) = true →
  Programs.interpret s.config (s.state t) (s.action t) = PMF.pure (s.state (t + 1))

def execution (s : Subject n Value) (start : initialized s) (network : networkConforms s)
    (processors : processorsConform s) : Run s.config where
  state := s.state
  action := s.action
  initial_eq := start
  step_eq t := by
    cases h : isLocal (s.action t) with
    | false => exact network t h
    | true =>
      have eq := processors t h
      rw [Programs.interpret_eq] at eq
      have member : s.state (t + 1) ∈ (PMF.pure (step s.config (s.state t) (s.action t))).support := by
        rw [eq]; simp
      simpa using member

def premises : List (Premise (Subject n Value)) := [
  ⟨"initialization/empty-durable-state", "The session starts with empty inboxes and durable slots.", initialized⟩,
  ⟨"network/authenticated-session-transitions", "Network events obey authenticated, session-tagged delivery and fault-identity injection rules, preserving unrelated durable state.", networkConforms⟩,
  ⟨"processors/local-program-persistent-commit", "Local events execute the proved participant Process and persist its own slots without rollback or extra writes.", processorsConform⟩,
  ⟨"membership/byzantine-bound", "At most f faulty identities for this instance, with n > 3f and a common fixed configuration.", fun s => Resilient s.config⟩]

def agreementArgument : Argument (Subject n Value) premises where
  name := "broadcast/generic-local-program-agreement"
  description := "Cross-time agreement for arbitrary committee sizes and payload types, with separate network and processor contracts."
  dependencies := ["initialization/empty-durable-state", "network/authenticated-session-transitions",
    "processors/local-program-persistent-commit", "membership/byzantine-bound"]
  known := by simp [premises]
  conclusion s := Properties.Agreement (↑(honest s.config) : Set (Fin n)) (fun state i => state.delivered i) s.state
  proof s evidence := by
    have start : initialized s := evidence ((premises (n := n) (Value := Value))[0]'(by simp [premises])) (by simp [premises]) (by simp [premises])
    have network : networkConforms s := evidence ((premises (n := n) (Value := Value))[1]'(by simp [premises])) (by simp [premises]) (by simp [premises])
    have processors : processorsConform s := evidence ((premises (n := n) (Value := Value))[2]'(by simp [premises])) (by simp [premises]) (by simp [premises])
    have bound : Resilient s.config := evidence ((premises (n := n) (Value := Value))[3]'(by simp [premises])) (by simp [premises]) (by simp [premises])
    exact cross_time_agreement s.config bound (execution s start network processors)

/-- Non-vacuity for any actual model execution; processors are connected through
an equality proved from the local programs, not through a new axiom. -/
theorem execution_conforms (C : Config n Value) (run : Run C) :
    initialized ⟨C, run.state, run.action⟩ ∧ networkConforms ⟨C, run.state, run.action⟩ ∧
      processorsConform ⟨C, run.state, run.action⟩ := by
  refine ⟨run.initial_eq, fun t _ => run.step_eq t, ?_⟩
  intro t _
  simp only [Programs.interpret_eq]
  congr 1
  exact (run.step_eq t).symm
end Dovetail.Consensus.ReliableBroadcast.Contracts
