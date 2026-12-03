import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Dovetail.Runtime.Ballot
import Dovetail.Runtime.Projection

open Lean Dovetail.Consensus.UnanimousBallot

def dispatch (input : Json) : Except String Json := do
  let operation : String ← input.getObjValAs? String "operation"
  match operation with
  | "tally" =>
    let choices ← input.getObjValAs? Nat "choices"
    let ballots ← input.getObjValAs? (List Nat) "ballots"
    if choices > 16 then throw "choice limit exceeded"
    if ballots.length > 3 then throw "ballot limit exceeded"
    return toJson (tally choices ballots)
  | "lock" =>
    let previous ← input.getObjValAs? (Option String) "previous"
    let proposed ← input.getObjValAs? String "proposed"
    return toJson (lockAllowed previous proposed)
  | "complete" =>
    let signers ← input.getObjValAs? (List Nat) "signers"
    return toJson (complete signers)
  | "project" =>
    let allowed ← input.getObjValAs? (List String) "allowed"
    let query ← input.getObjValAs? (List String) "query"
    let data ← input.getObjValAs? Dovetail.Exchange.DataAccess.Dataset "data"
    if allowed.length > 64 || query.length > 64 || data.length > 100000 then
      throw "projection limit exceeded"
    return toJson (Dovetail.Exchange.DataAccess.answer { allowed := allowed } data query)
  | _ => throw "unsupported operation"

def main : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  if line.utf8ByteSize > 1048576 then
    (← IO.getStdout).putStrLn "{\"ok\":false,\"error\":\"input limit exceeded\"}"
    return 1
  let result := Json.parse line >>= dispatch
  let response := match result with
    | .ok value => Json.mkObj [("ok", toJson true), ("result", value)]
    | .error message => Json.mkObj [("ok", toJson false), ("error", toJson message)]
  (← IO.getStdout).putStrLn response.compress
  return if result.isOk then 0 else 1
