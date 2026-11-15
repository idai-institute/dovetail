import Dovetail.Examples.UseCases.Procurement
import Dovetail.Examples.UseCases.PublicProject
import Dovetail.Examples.UseCases.FacilityLocation
import Dovetail.Examples.UseCases.BilateralTrade
import Dovetail.Examples.UseCases.Housing
import Dovetail.Examples.UseCases.SponsoredSearch
import Dovetail.Examples.UseCases.CongestionRouting
import Dovetail.Examples.UseCases.BandwidthMarket
import Dovetail.Examples.UseCases.Plurality
import Dovetail.Examples.UseCases.PeerPrediction
import Dovetail.Examples.UseCases.QuorumCommit
import Dovetail.Examples.UseCases.CommitteeHandover
import Dovetail.Examples.UseCases.RandomizedResponse
import Lean.Data.Json.Basic

open Dovetail Dovetail.Examples.UseCases
open Dovetail.Mechanisms

def executeSealed {n : ℕ} (M : Sealed n) (messages : Fin n → Message M.Report) : Option M.Outcome :=
  M.outcome (M.transition (M.transition M.initial true messages) true (fun _ => .silence))

def outcomeJson {n : ℕ} (M : Sealed n) (messages : Fin n → Message M.Report)
    (encode : M.Outcome → Lean.Json) : Lean.Json :=
  match executeSealed M messages with | none => .null | some out => encode out

def rationalJson (r : ℚ) : Lean.Json := .str (toString r)
def nodeJson {n : ℕ} (node : Option (Fin n)) : Lean.Json :=
  match node with | none => .null | some i => Lean.toJson i.val

def main : IO Unit := do
  let procurement := outcomeJson Procurement.mechanism (fun i => .submit (Procurement.ringCosts i))
    (fun out => .mkObj [("winner", nodeJson out.1), ("payment", Lean.toJson out.2.val)])
  let ring := outcomeJson Procurement.mechanism ![.submit (0 : Fin 5), .abstain, .submit (4 : Fin 5)]
    (fun out => Lean.toJson out.2.val)
  let project := outcomeJson PublicProject.mechanism (fun _ => .submit (2 : Fin 5))
    (fun out => .mkObj [("build", Lean.toJson out.1), ("sponsor_subsidy", Lean.toJson (PublicProject.subsidy out))])
  let facility := outcomeJson FacilityLocation.mechanism (fun i => .submit (FacilityLocation.peaks i))
    (fun out => Lean.toJson out.val)
  let trade := outcomeJson BilateralTrade.mechanism ![.submit (4 : Fin 5), .submit (0 : Fin 5)] (Lean.toJson (α := Bool))
  let missed := outcomeJson BilateralTrade.mechanism ![.submit (1 : Fin 5), .submit (0 : Fin 5)] (Lean.toJson (α := Bool))
  let houses := outcomeJson Housing.mechanism (fun _ => .submit (0 : Fin 6))
    (fun out => Lean.toJson ((List.finRange 3).map (fun i => (out i).val)))
  let search := outcomeJson SponsoredSearch.mechanism (fun i => .submit (SponsoredSearch.witnessValues i))
    (fun out => .mkObj [
      ("clicks", Lean.toJson ((List.finRange 3).map (fun i => (out.1 i).val))),
      ("payments", Lean.toJson ((List.finRange 3).map (fun i => (out.2 i).val)))])
  let routing := outcomeJson CongestionRouting.mechanism (fun i => .submit (CongestionRouting.recommended i))
    (fun out => .mkObj [("latency", Lean.toJson (CongestionRouting.totalLatency out)),
      ("tolls", Lean.toJson ((List.finRange 3).map (CongestionRouting.toll out)))])
  let bandwidth := outcomeJson BandwidthMarket.mechanism (fun _ => .submit (1 : Fin 3))
    (fun out => .mkObj [("share", rationalJson (BandwidthMarket.share out 0)),
      ("payoff", rationalJson (BandwidthMarket.payoff out 0))])
  let voteTruth := outcomeJson Plurality.mechanism Plurality.truthful (fun out => Lean.toJson out.val)
  let voteStrategic := outcomeJson Plurality.mechanism Plurality.strategic (fun out => Lean.toJson out.val)
  let pooling := outcomeJson PeerPrediction.mechanism (fun _ => .submit false) (Lean.toJson (α := Bool))
  let quorum := QuorumCommit.execute ⟨7, {0}⟩ (QuorumCommit.deliveryScript {0} true)
  let fork := QuorumCommit.execute ⟨7, {0,1}⟩ QuorumCommit.splitScript
  let handover := Consensus.Reconfiguration.execute (CommitteeHandover.handover true)
  let beforeSwitch := Consensus.Reconfiguration.execute CommitteeHandover.unsafePrefix
  let repaired := Consensus.Reconfiguration.invoke beforeSwitch 3 (.newCommit 7 false [2,3])
  let output := Lean.Json.mkObj [
    ("procurement", .mkObj [("truthful", procurement), ("ring_payment", ring)]),
    ("public_project", project), ("facility_location", facility),
    ("bilateral_trade", .mkObj [("trade", trade), ("missed_gains", missed)]),
    ("housing", houses), ("sponsored_search", search), ("congestion_routing", routing),
    ("bandwidth_market", bandwidth),
    ("plurality", .mkObj [("truthful_winner", voteTruth), ("strategic_winner", voteStrategic)]),
    ("peer_prediction", pooling),
    ("quorum_commit", .mkObj [("honest_decisions", Lean.toJson [quorum.decided 1, quorum.decided 2, quorum.decided 3]),
      ("two_fault_fork", Lean.toJson [fork.decided 2, fork.decided 3])]),
    ("committee_handover", .mkObj [("old_new_decisions", Lean.toJson [handover.decided 0, handover.decided 3]),
      ("repaired_fork_attempt", Lean.toJson [repaired.decided 0, repaired.decided 3])]),
    ("randomized_response", Lean.toJson ((List.finRange 4).map (RandomizedResponse.randomize true)))]
  IO.println output.compress
