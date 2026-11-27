import DovetailAuctions.Cli.Mechanisms

/-! # Output and input conversion shared by the command line and the interactive mode
(not proved). -/

namespace DovetailAuctions.Cli
open Lean (Json toJson)

/-! ## From text to JSON inputs -/

def listElement (s : String) : Json :=
  let t := s.trimAscii.toString
  if t == "-" then .null else match t.toNat? with
    | some n => toJson n
    | none => .str t

/-- `3,2,0,-` → `[3, 2, 0, null]`. Spaces are allowed, and so are surrounding
brackets: `[3, 2, 0, -]`. -/
def listValue (s : String) : Json :=
  let t := s.trimAscii.toString
  let t := if t.startsWith "[" && t.endsWith "]" then ((t.drop 1).dropEnd 1).toString else t
  .arr ((t.splitOn ",").map listElement).toArray

/-- `0+1;1;-` → `[[0, 1], [1], []]` (resources needed by each participant). -/
def groupsValue (s : String) : Json :=
  .arr ((s.splitOn ";").map fun g =>
    let g := g.trimAscii.toString
    if g == "-" || g.isEmpty then Json.arr #[]
    else .arr ((g.splitOn "+").map listElement).toArray).toArray

/-! ## Output -/

def guaranteeLines (m : MechanismId) : List String :=
  let gs := guarantees m
  let proved := gs.filter (·.kind == .proved)
  let limits := gs.filter (·.kind == .limit)
  let render (mark : String) (g : Guarantee) : List String :=
    [s!"  {mark} {g.text}", s!"      {", ".intercalate (g.theorems.map toString)}"]
  ["Proved in Lean for this code:"] ++ proved.flatMap (render "✓") ++
    (if limits.isEmpty then [] else ["Proved limits:"] ++ limits.flatMap (render "!")) ++
    [scopeNote]

def guaranteesJson (m : MechanismId) : Json :=
  toJson ((guarantees m).map fun g =>
    Json.mkObj [("kind", .str (if g.kind == .proved then "proved" else "limit")),
                ("text", .str g.text),
                ("theorems", toJson (g.theorems.map toString))])

/-- Human-readable result, followed by the guarantees. -/
def printHuman (m : MechanismId) (name : Option String) (report : Report) : IO Unit := do
  let label := match name with | some n => s!"{n} · " | none => ""
  IO.println s!"{label}{(describe m).title} · offline"
  for l in report.lines do IO.println l
  IO.println ""
  for l in guaranteeLines m do IO.println l

def readInputFile (path : String) : IO (Except String Inputs) := do
  let text ← try IO.FS.readFile path catch e => return .error s!"cannot read {path}: {e}"
  match Json.parse text with
  | .error e => return .error s!"{path} is not valid JSON: {e}"
  | .ok j => return objInputs j path

end DovetailAuctions.Cli
