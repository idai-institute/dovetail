import Lean.Data.Json
import Dovetail.Exchange.DataAccess.Basic

/-! Trusted executor glue for data-access packages. An entrypoint is
`def main : IO UInt32 := Dovetail.Exchange.DataAccess.Exec.serve Candidate.code`.
It reads one JSON object on stdin,
  {"dataset": [{"field": "value", ...}, ...], "queries": [["field", ...], ...]}
and prints {"answers": [[{"field": "value", ...}, ...], ...]}, one reply per query.
Non-string JSON values are read as their compact JSON text. Object keys are
read in sorted order (Lean's JSON objects are ordered maps). -/
namespace Dovetail.Exchange.DataAccess.Exec
open Lean

def valueText : Json → String
  | .str s => s
  | j => j.compress

def rowOfJson : Json → Except String Row
  | .obj fields => pure (fields.foldl (fun acc key value => acc ++ [(key, valueText value)]) [])
  | _ => throw "each dataset row must be a JSON object"

def rowToJson (row : Row) : Json :=
  Json.mkObj (row.map fun entry => (entry.1, Json.str entry.2))

def fieldOfJson : Json → Except String String
  | .str s => pure s
  | _ => throw "query fields must be strings"

def queryOfJson : Json → Except String Query
  | .arr fields => fields.toList.mapM fieldOfJson
  | _ => throw "each query must be a list of field names"

def process (code : Code) (input : Json) : Except String Json := do
  let rows ← (← input.getObjVal? "dataset").getArr?
  let dataset ← rows.toList.mapM rowOfJson
  let queries ← ((← input.getObjVal? "queries").getArr?) >>= fun qs => qs.toList.mapM queryOfJson
  let answers := queries.map fun q => Json.arr ((code dataset q).map rowToJson).toArray
  pure (Json.mkObj [("answers", Json.arr answers.toArray)])

partial def readAll (stream : IO.FS.Stream) (acc : String := "") : IO String := do
  let line ← stream.getLine
  if line.isEmpty then pure acc else readAll stream (acc ++ line)

def serve (code : Code) : IO UInt32 := do
  let text ← readAll (← IO.getStdin)
  match Json.parse text >>= process code with
  | .ok out =>
    IO.println out.compress
    pure 0
  | .error message =>
    IO.eprintln s!"error: {message}"
    pure 1

end Dovetail.Exchange.DataAccess.Exec
