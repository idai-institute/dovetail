import Dovetail.Mechanisms.CostSharing.Scenarios
import Lean.Data.Json.Basic

open Dovetail.Mechanisms.CostSharing
open Dovetail.Mechanisms.CostSharing.Scenarios

def summary {n m : Nat} (D : Resources n m) (truth reports : Values n) : Lean.Json :=
  let S := D.rule.choose reports
  Lean.Json.mkObj [
    ("served", Lean.toJson (((List.finRange n).filter (fun i => i ∈ S)).map Fin.val)),
    ("payments", Lean.toJson ((List.finRange n).map (fun i => toString (D.rule.payment S i)))),
    ("utilities", Lean.toJson ((List.finRange n).map (fun i => toString (D.rule.utility truth S i)))),
    ("cost", Lean.toJson (toString (D.totalCost S)))]

def main : IO Unit := IO.println (Lean.Json.mkObj [
  ("infrastructure", summary infrastructure (valueProfile values) (reported reports)),
  ("withdrawal", summary infrastructure (valueProfile values) (reported withdrawal)),
  ("subscription_truth", summary subscription subscriptionValues subscriptionValues),
  ("subscription_attack", summary subscription subscriptionValues subsidizedReports),
  ("side_transfers", Lean.toJson ((List.finRange 3).map (fun i => toString (transfers i)))),
  ("welfare_loss", summary subscription lowValues lowValues),
  ("feasible_alternative_welfare", Lean.toJson (toString (welfare lowValues {0, 1}))),
  ("one_pass_truthful_utility", Lean.toJson (toString (subscription.rule.utility subscriptionValues (onePass subscriptionValues) 1))),
  ("one_pass_abstaining_utility", Lean.toJson (toString (subscription.rule.utility subscriptionValues (onePass (Function.update subscriptionValues 1 (-1))) 1))),
  ("ex_ante_honest", Lean.toJson [toString (insuranceHonest 0), toString (insuranceHonest 1)]),
  ("ex_ante_attack", Lean.toJson [toString (insuranceAttack 0), toString (insuranceAttack 1)])]).compress
