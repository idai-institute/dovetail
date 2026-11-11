import Dovetail.Mechanisms.FragmentFunding.Scenarios
import Lean.Data.Json.Basic

open Dovetail.Mechanisms.CostSharing Dovetail.Mechanisms.FragmentFunding
open Dovetail.Mechanisms.FragmentFunding.Scenarios

def summary {n m k : Nat} {D : Resources n m} (A : Aliases D k)
    (v : Values n) (bids : Values k) : Lean.Json :=
  let S := (rule A.resources).choose bids
  Lean.Json.mkObj [
    ("served_aliases", Lean.toJson (((List.finRange k).filter (fun a => a ∈ S)).map Fin.val)),
    ("completed_owners", Lean.toJson (((List.finRange n).filter (fun i => i ∈ A.completed S)).map Fin.val)),
    ("owner_charges", Lean.toJson ((List.finRange n).map (fun i => toString (A.charge S i)))),
    ("owner_utilities", Lean.toJson ((List.finRange n).map (fun i => toString (A.utility v S i)))),
    ("cost", Lean.toJson (toString (A.resources.totalCost S)))]

def main : IO Unit := IO.println (Lean.Json.mkObj [
  ("split", summary splitWorkload (valueProfile values) splitBids),
  ("partial", summary splitWorkload (valueProfile values) partialBids),
  ("clones", summary clones clubValues cloneBids),
  ("equal_split_truth_charge", Lean.toJson (toString (club.rule.payment (club.rule.choose clubValues) 0))),
  ("equal_split_clone_charge", Lean.toJson (toString
    ((clones.owned (clones.resources.rule.choose cloneBids) 0).sum
      (fun a => clones.resources.rule.payment (clones.resources.rule.choose cloneBids) a)))),
  ("invented_demands_truth_utility", Lean.toJson (toString ((rule unrestrictedTruth).utility unrestrictedValues {0} 0))),
  ("invented_demands_attack_utility", Lean.toJson (toString ((9/4 : Rat) -
    ((rule extraResources).payment extraServed 2 + (rule extraResources).payment extraServed 3))))]).compress
