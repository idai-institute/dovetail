import Dovetail.Examples.SchellingOracleAssumptions
import Lean.Data.Json

open Dovetail.Mechanisms.SchellingOracle Dovetail.Examples.SchellingOracle

/-! Runs one vote of five voters on the installations the premises are about:
the certified oracle, one with a larger stake, one whose stake is not
collected and one whose briber does not pay. The result of each vote is the
certified function of the count of yes votes. What voter zero is paid and what
the briber pays are recomputed in whole numbers from the installation's
fields. It prints voter zero's pay when all vote the true answer, when it
alone switches to the target, and when all vote for the target, and the result
of honest votes by informed and by mistaken voters. -/

def votesOf (votes : Fin 5 → Bool) : List Bool := (List.finRange 5).map votes

def outcomeOf (votes : Fin 5 → Bool) : Bool := result 5 (yesCount votes)

/-- What voter zero is paid: the reward if its vote matches the result and the
loss of what is in fact collected otherwise, and what the briber in fact pays
if it voted for the target and the result is not the target. -/
def voterZeroPay (s : Installation) (votes : Fin 5 → Bool) : Int :=
  (if votes 0 == outcomeOf votes then (s.reward : Int) else -(s.slashed : Int)) +
    (if votes 0 == s.target && outcomeOf votes != s.target then (s.paid : Int) else 0)

/-- What the briber pays in all. -/
def briberCost (s : Installation) (votes : Fin 5 → Bool) : Nat :=
  if outcomeOf votes != s.target then
    ((votesOf votes).filter fun v => v == s.target).length * s.paid
  else 0

def installationJson (s : Installation) : Lean.Json :=
  Lean.Json.mkObj [
    ("reward", Lean.toJson s.reward),
    ("posted_stake", Lean.toJson s.stake),
    ("slashed", Lean.toJson s.slashed),
    ("promised", Lean.toJson s.promised),
    ("paid", Lean.toJson s.paid),
    ("truthful_pay", Lean.toJson (voterZeroPay s informed)),
    ("lone_target_vote_pay", Lean.toJson (voterZeroPay s (loneAgainst s.target))),
    ("all_target_pay", Lean.toJson (voterZeroPay s (fun _ => s.target))),
    ("briber_cost_lone", Lean.toJson (briberCost s (loneAgainst s.target))),
    ("briber_cost_all_target", Lean.toJson (briberCost s (fun _ => s.target)))]

def main : IO Unit := do
  let output := Lean.Json.mkObj [
    ("protocol", .str "schelling-oracle"),
    ("voters", Lean.toJson (5 : Nat)),
    ("target", Lean.toJson specified.target),
    ("specified", installationJson specified),
    ("guarded", installationJson guarded),
    ("unslashed", installationJson unslashed),
    ("unpaid", installationJson unpaid),
    ("informed_votes", Lean.toJson (votesOf informed)),
    ("informed_result", Lean.toJson (outcomeOf informed)),
    ("mistaken_votes", Lean.toJson (votesOf mistaken)),
    ("mistaken_result", Lean.toJson (outcomeOf mistaken)),
    ("all_target_result", Lean.toJson (outcomeOf (fun _ => specified.target)))]
  IO.println output.compress
