import Dovetail.Mechanisms.Combinatorial.Scenarios
import Dovetail.Privacy.PrivateSelection.Scenarios
import Dovetail.Consensus.ReliableBroadcast.Programs
import Dovetail.Consensus.ReliableBroadcast.Composition
import Lean.Data.Json.Basic

namespace CA
open Dovetail.Mechanisms.Combinatorial
open Dovetail.Mechanisms.Combinatorial.Scenarios

def resultJson (r : Submitted 3 2 20) : Lean.Json :=
  let out := settle menu r
  Lean.Json.mkObj [
    ("owners", Lean.toJson ((List.finRange 2).map (fun item => (out.assignment item).map Fin.val))),
    ("payments", Lean.toJson ((List.finRange 3).map (fun i => toString (out.payments i)))),
    ("true_utilities", Lean.toJson ((List.finRange 3).map (fun i => toString (outcomeUtility trueValues out i))))]

def report : Lean.Json := Lean.Json.mkObj [
  ("truthful", resultJson reports),
  ("colluding", resultJson colluding),
  ("greedy_truthful_utility", Lean.toJson (toString (greedyUtility reports 1))),
  ("greedy_lying_utility", Lean.toJson (toString (greedyUtility profitableLie 1))),
  ("enumerated_assignments", Lean.toJson (allAssignments 3 2).length)]
end CA

namespace PS
open Dovetail.Privacy.PrivateSelection
open Dovetail.Privacy.PrivateSelection.Scenarios

def counts (input : Data) : List Nat :=
  let outcomes := tickets (rationalWeights tuning classifier input)
  (List.finRange 3).map (fun i => outcomes.count i)

def report : Lean.Json := Lean.Json.mkObj [
  ("scores", Lean.toJson ((List.finRange 3).map (score classifier data))),
  ("exact_ticket_counts", Lean.toJson (counts data)),
  ("neighbor_ticket_counts", Lean.toJson (counts neighbor)),
  ("candidate_count", Lean.toJson (3 : Nat)),
  ("privacy_budget_formula", .str "queries * 2 * log(numerator / denominator)"),
  ("gentle_tuning", Lean.toJson [gentle.numerator, gentle.denominator])]
end PS

def main : IO Unit := IO.println (Lean.Json.mkObj [("allocation", CA.report), ("privacy", PS.report)]).compress
