import Dovetail.Consensus.ReliableBroadcast.Specification
import Dovetail.Protocol.Async.Composition

namespace Dovetail.Consensus.ReliableBroadcast
namespace Sessions
variable {n : ℕ} {Value Index : Type} [DecidableEq Value] [DecidableEq Index]
variable (configs : Index → Config n Value)

abbrev Run := Protocol.Async.Composition.Run (fun _ : Index => (initial : State n Value))
  (fun i => step (configs i))

def project (run : Run configs) (i : Index) : ReliableBroadcast.Run (configs i) :=
  Protocol.Async.Composition.project .idle (fun _ _ => rfl) run i

def Fair (run : Run configs) : Prop :=
  run.WeakFair (fun s task => Enabled (configs task.1) (s task.1) task.2)

theorem project_fair (run : Run configs) (fair : Fair configs run) (i : Index) :
    ReliableBroadcast.Fair (project configs run i) :=
  Protocol.Async.Composition.fair_project (fun i => Enabled (configs i)) .idle (fun _ _ => rfl) run fair i

theorem agreement (resilient : ∀ i, Resilient (configs i)) (run : Run configs) (i : Index) :
    Properties.Agreement (↑(honest (configs i)) : Set (Fin n))
      (fun s j => s.delivered j) (fun t => run.state t i) :=
  (correct (configs i) (resilient i)).agreement (project configs run i)

theorem validity (resilient : ∀ i, Resilient (configs i)) (run : Run configs)
    (fair : Fair configs run) (i : Index) (source : (configs i).sender ∉ (configs i).faults)
    (valid : (configs i).valid (configs i).input = true) :
    ∃ t, ∀ j ∈ honest (configs i), (run.state t i).delivered j = some (configs i).input :=
  (correct (configs i) (resilient i)).validity (project configs run i)
    (project_fair configs run fair i) source valid

theorem totality (resilient : ∀ i, Resilient (configs i)) (run : Run configs)
    (fair : Fair configs run) (i : Index) (t : ℕ) (j : Fin n) (v : Value)
    (accepted : (run.state t i).delivered j = some v) :
    ∃ u, t ≤ u ∧ ∀ k ∈ honest (configs i), (run.state u i).delivered k = some v :=
  (correct (configs i) (resilient i)).totality (project configs run i)
    (project_fair configs run fair i) t j v accepted

omit [DecidableEq Index] in
/-- A shared network may route a genuine packet to the wrong session. Unique
session identifiers cause it to be rejected, even if its sender is honest there. -/
theorem misrouting_rejected (unique : Function.Injective (fun i => (configs i).session))
    (i j : Index) (different : i ≠ j) (s : State n Value) (receiver sender : Fin n)
    (phase : Phase) (value : Value) :
    step (configs j) s (.receive receiver (message (configs i) sender phase value)) = s := by
  apply stale_message_rejected
  exact fun h => different (unique h)

/-- Sending and processing another session leaves this session's entire state,
including its persistent inbox and output, unchanged. -/
theorem isolated (s : Index → State n Value) (i j : Index) (different : i ≠ j) (a : Action n Value) :
    Protocol.Async.Composition.transition (fun k => step (configs k)) s (j, a) i = s i := by
  simp [Protocol.Async.Composition.transition, different]

/-- The shared transport authenticates against the union of all sessions' send
logs. Routing then uses only the public session identifier. -/
def SharedSent (s : Index → State n Value) (m : Message n Value) : Prop :=
  ∃ i, Sent (configs i) (s i) m

omit [DecidableEq Value] [DecidableEq Index] in
theorem routing_exact (unique : Function.Injective (fun i => (configs i).session))
    (s : Index → State n Value) (j : Index) (m : Message n Value) :
    (SharedSent configs s m ∧ m.session = (configs j).session) ↔ Sent (configs j) (s j) m := by
  constructor
  · rintro ⟨⟨i, sent⟩, header⟩
    have eq : i = j := unique (sent.1.symm.trans header)
    simpa [eq] using sent
  · intro sent
    exact ⟨⟨j, sent⟩, sent.1⟩

noncomputable def sharedReceive (s : Index → State n Value) (j : Index) (receiver : Fin n)
    (m : Message n Value) : Index → State n Value := by
  classical
  exact if SharedSent configs s m ∧ m.session = (configs j).session then
    Function.update s j {s j with inbox := Function.update (s j).inbox receiver (insert m ((s j).inbox receiver))}
    else s

/-- Actual union-of-sends authentication and header demultiplexing refine the
session product. No stronger invisible session-origin label is required. -/
theorem shared_transport_refines (unique : Function.Injective (fun i => (configs i).session))
    (s : Index → State n Value) (j : Index) (receiver : Fin n) (m : Message n Value) :
    sharedReceive configs s j receiver m =
      Protocol.Async.Composition.transition (fun i => step (configs i)) s (j, .receive receiver m) := by
  classical
  simp only [sharedReceive, routing_exact configs unique, Protocol.Async.Composition.transition, step]
  by_cases h : Sent (configs j) (s j) m <;> simp [h]

end Sessions
end Dovetail.Consensus.ReliableBroadcast
