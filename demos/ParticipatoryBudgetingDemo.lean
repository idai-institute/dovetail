import Dovetail.Institutions.ParticipatoryBudgeting.Progress
import Lean.Data.Json

open Dovetail.Institutions.ParticipatoryBudgeting

def render {n m : Nat} (E : Election n m) : Lean.Json :=
  let s := E.settled
  let replay := (List.finRange m).map (fun p => (E.pay p s).2)
  Lean.Json.mkObj [
    ("selected", Lean.toJson (((List.finRange m).filter (fun p => p ∈ s.outcome.getD ∅)).map Fin.val)),
    ("paid", Lean.toJson (((List.finRange m).filter (fun p => p ∈ s.paid)).map Fin.val)),
    ("cash", Lean.toJson s.cash),
    ("credits", Lean.toJson ((List.finRange m).map s.credit)),
    ("retry_accepted", Lean.toJson replay),
    ("calls", Lean.toJson (m + 1))]

def solve (j : Lean.Json) : Except String Lean.Json := do
  let budget ← j.getObjValAs? Nat "budget"
  let costs ← j.getObjValAs? (Array Nat) "costs"
  let scores ← j.getObjValAs? (Array (Array Nat)) "scores"
  if scores.size == 0 then throw "At least one voter is required"
  if scores.any (fun row => row.size != costs.size) then throw "Score rows must match the project count"
  let E : Election scores.size costs.size :=
    ⟨budget, fun p => costs[p], fun i p => (scores[i]).getD p.val 0⟩
  return render E

/-- JSON-lines interface for independent finite cross-checks. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := (Lean.Json.parse line).bind solve
    match result with
    | .ok value => output.putStrLn value.compress
    | .error message => output.putStrLn (Lean.Json.mkObj [("error", Lean.toJson message)]).compress
