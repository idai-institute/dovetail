import Dovetail.Consensus.ReliableBroadcast.Scenarios
import Lean.Data.Json.Basic

open Dovetail.Consensus.ReliableBroadcast
open Dovetail.Consensus.ReliableBroadcast.Scenarios

def main : IO Unit := do
  let recovered := execute malicious recoveredScript
  let output := Lean.Json.mkObj [
    ("protocol", .str "validated-asynchronous-reliable-broadcast"),
    ("honest_delivery", Lean.toJson (outputs (execute correct honestScript))),
    ("first_acceptance", Lean.toJson (outputs (execute malicious splitPrefix))),
    ("after_honest_recovery", Lean.toJson (outputs recovered)),
    ("recovered_node_initial_echo", Lean.toJson (recovered.echoed 3)),
    ("duplicate_flood", Lean.toJson (outputs (execute malicious floodingScript))),
    ("too_many_faults", Lean.toJson (outputs (execute excessive forkScript))),
    ("without_ready_relay", Lean.toJson (outputs (recoveredScript.foldl (noRelayStep malicious) initial))),
    ("honest_transmissions", Lean.toJson (honestTransmissions correct (execute correct honestScript))),
    ("recovery_trace_steps", Lean.toJson recoveredScript.length)]
  IO.println output.compress
