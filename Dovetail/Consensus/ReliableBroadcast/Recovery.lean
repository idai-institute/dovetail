import Dovetail.Consensus.ReliableBroadcast.Specification
import Dovetail.Protocol.Async.Suspension

namespace Dovetail.Consensus.ReliableBroadcast.Recovery
variable {n : ℕ} {Value : Type} [DecidableEq Value]

def owner (C : Config n Value) : Action n Value → Option (Fin n)
  | .start => some C.sender
  | .echo i _ | .ready i _ | .deliver i _ => some i
  | _ => none

abbrev Run (C : Config n Value) := Protocol.Async.Suspension.Run initial (step C) (owner C)

def project (C : Config n Value) (run : Run C) : ReliableBroadcast.Run C :=
  Protocol.Async.Suspension.project .idle (fun _ => rfl) run

theorem agreement (C : Config n Value) (resilient : Resilient C) (run : Run C) :
    Properties.Agreement (↑(honest C) : Set (Fin n)) (fun s i => s.delivered i)
      (fun t => (run.state t).durable) := (correct C resilient).agreement (project C run)

theorem totality (C : Config n Value) (resilient : Resilient C) (run : Run C)
    (fair : run.WeakFair (Protocol.Async.Suspension.Enabled (owner := owner C) (Enabled C)))
    (recovered : ∃ cutoff, ∀ t, cutoff ≤ t → ∀ a, Enabled C (run.state t).durable a →
      Protocol.Async.Suspension.available (owner C) (run.state t) a)
    (t : ℕ) (i : Fin n) (v : Value) (delivered : (run.state t).durable.delivered i = some v) :
    ∃ u, t ≤ u ∧ ∀ j ∈ honest C, (run.state u).durable.delivered j = some v :=
  (correct C resilient).totality (project C run)
    (Protocol.Async.Suspension.fair_project (Enabled C) .idle (fun _ => rfl) run fair recovered) t i v delivered
end Dovetail.Consensus.ReliableBroadcast.Recovery
