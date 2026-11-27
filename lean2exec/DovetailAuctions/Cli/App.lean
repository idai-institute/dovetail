import DovetailAuctions.Cli.Mechanisms

/-! # Command line (not proved)

Argument parsing, the commands `list`, `info`, `guarantees` and `run`, and output
formatting. Exit codes: 0 success, 2 invalid usage or input, 1 an internal
consistency check failed (this should never happen). -/

namespace DovetailAuctions.Cli
open Lean (Json toJson)

def version : String := "0.1.0"

/-! ## Arguments -/

/-- Options that take a value. -/
def valueOptions : List String :=
  ["name", "mode", "input", "bids", "costs", "values", "faults", "buyer", "seller",
   "value", "cost", "bound", "participants", "resources", "needs", "preset"]

/-- Options without a value. -/
def flagOptions : List String := ["json", "compare-gsp", "help", "version"]

structure Args where
  positional : Array String := #[]
  options : Array (String × String) := #[]

def Args.get? (a : Args) (key : String) : Option String :=
  (a.options.find? (·.1 == key)).map (·.2)

def Args.has (a : Args) (key : String) : Bool := (a.get? key).isSome

partial def parseArgsFrom : List String → Args → Parse Args
  | [], acc => pure acc
  | arg :: rest, acc => do
    if arg == "-h" then return ← parseArgsFrom rest { acc with options := acc.options.push ("help", "true") }
    if !arg.startsWith "--" || arg == "--" then
      return ← parseArgsFrom rest { acc with positional := acc.positional.push arg }
    let (key, inline) := match (arg.drop 2).toString.splitOn "=" with
      | [k] => (k, none)
      | k :: vs => (k, some ("=".intercalate vs))
      | [] => ("", none)
    if acc.has key then throw s!"option --{key} given twice"
    if flagOptions.contains key then
      if inline.isSome then throw s!"option --{key} takes no value"
      parseArgsFrom rest { acc with options := acc.options.push (key, "true") }
    else if valueOptions.contains key then
      match inline, rest with
      | some v, _ => parseArgsFrom rest { acc with options := acc.options.push (key, v) }
      | none, v :: rest' => parseArgsFrom rest' { acc with options := acc.options.push (key, v) }
      | none, [] => throw s!"option --{key} needs a value"
    else
      throw s!"unknown option --{key} (see dovetail-auctions --help)"

def parseArgs (args : List String) : Parse Args := parseArgsFrom args {}

/-! ## From command-line flags to JSON inputs -/

def listElement (s : String) : Json :=
  let t := s.trimAscii.toString
  if t == "-" then .null else match t.toNat? with
    | some n => toJson n
    | none => .str t

/-- `3,2,0,-` → `[3, 2, 0, null]`. -/
def listValue (s : String) : Json :=
  .arr ((s.splitOn ",").map listElement).toArray

/-- `0+1;1;-` → `[[0, 1], [1], []]` (resources needed by each participant). -/
def groupsValue (s : String) : Json :=
  .arr ((s.splitOn ";").map fun g =>
    let g := g.trimAscii.toString
    if g == "-" || g.isEmpty then Json.arr #[]
    else .arr ((g.splitOn "+").map listElement).toArray).toArray

/-- Mechanism inputs given as flags, converted to the JSON form. -/
def flagInputs (a : Args) : Inputs :=
  let lists := ["bids", "costs", "values", "faults"]
  let nats := ["buyer", "seller", "value", "cost", "bound", "participants", "resources"]
  a.options.toList.filterMap fun (k, v) =>
    if lists.contains k then some (k, listValue v)
    else if nats.contains k then some (k, listElement v)
    else if k == "needs" then some (k, groupsValue v)
    else if k == "preset" then some (k, .str v)
    else if k == "compare-gsp" then some (k, .bool true)
    else none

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

def helpText : String := s!"\
dovetail-auctions {version}: run auction and market mechanisms whose rules are proved in Lean.

Usage:
  dovetail-auctions list                       list the mechanisms
  dovetail-auctions info <mechanism>           rules, inputs, example and guarantees
  dovetail-auctions guarantees [<mechanism>]   the proved guarantees and theorem names
  dovetail-auctions run <mechanism> [options] [inputs]
  dovetail-auctions --help | --version

Run options:
  --name TEXT              a label shown with the result
  --mode offline|online    online is not available yet and runs offline (default: offline)
  --json                   machine-readable output
  --input FILE             inputs as a JSON object (flags override its keys)

Inputs depend on the mechanism; see `dovetail-auctions info <mechanism>`.
Exit status: 0 success, 2 invalid usage or input, 1 internal consistency check failed."

def usageError (msg : String) : IO UInt32 := do
  IO.eprintln s!"error: {msg}"
  return 2

def mechanismArg (a : Args) (pos : Nat) : Except String MechanismId :=
  match a.positional[pos]? with
  | none => .error "missing mechanism name (see dovetail-auctions list)"
  | some k => match MechanismId.ofKey? k with
    | some m => .ok m
    | none => .error s!"unknown mechanism '{k}' (see dovetail-auctions list)"

def cmdList : IO UInt32 := do
  for m in MechanismId.all do
    IO.println s!"{m.key.pushn ' ' (16 - m.key.length)}{(describe m).summary}"
  return 0

def cmdInfo (m : MechanismId) : IO UInt32 := do
  let d := describe m
  IO.println d.title
  IO.println ""
  IO.println "Rules:"
  for r in d.rules do IO.println s!"  {r}"
  IO.println ""
  IO.println "Inputs:"
  for i in d.inputs do IO.println s!"  {i}"
  IO.println ""
  IO.println s!"Example:\n  {d.exampleCommand}"
  IO.println ""
  for l in guaranteeLines m do IO.println l
  return 0

def cmdGuarantees (only : Option MechanismId) : IO UInt32 := do
  let ms := match only with | some m => [m] | none => MechanismId.all
  for m in ms do
    IO.println s!"{(describe m).title}"
    for l in guaranteeLines m do IO.println l
    IO.println ""
  return 0

def readInputFile (path : String) : IO (Except String Inputs) := do
  let text ← try IO.FS.readFile path catch e => return .error s!"cannot read {path}: {e}"
  match Json.parse text with
  | .error e => return .error s!"{path} is not valid JSON: {e}"
  | .ok j => return objInputs j path

def cmdRun (m : MechanismId) (a : Args) : IO UInt32 := do
  let mode := (a.get? "mode").getD "offline"
  unless mode == "offline" || mode == "online" do
    return ← usageError s!"--mode must be offline or online, got '{mode}'"
  if a.positional.size > 2 then
    return ← usageError s!"unexpected argument '{a.positional[2]!}'"
  if mode == "online" then
    IO.eprintln "online mode is not available in this version; running offline"
  let fromFile ← match a.get? "input" with
    | none => pure (.ok [])
    | some path => readInputFile path
  let fromFile ← match fromFile with
    | .ok ins => pure ins
    | .error e => return ← usageError e
  let flags := flagInputs a
  let inputs := flags ++ fromFile.filter (fun (k, _) => !(flags.any (·.1 == k)))
  let d := describe m
  match d.run inputs with
  | .error e => usageError e
  | .ok report =>
    let name := a.get? "name"
    if a.has "json" then
      IO.println (Json.mkObj [
        ("mechanism", .str m.key), ("title", .str d.title),
        ("name", optionToJson Json.str name), ("mode", .str "offline"),
        ("requested_mode", .str mode),
        ("result", Json.mkObj report.json),
        ("consistency_check", Json.mkObj [("check", .str report.check),
                                          ("passed", toJson report.consistent)]),
        ("guarantees", guaranteesJson m), ("not_proved", .str scopeNote)]).pretty
    else
      let label := match name with | some n => s!"{n} · " | none => ""
      IO.println s!"{label}{d.title} · offline"
      for l in report.lines do IO.println l
      IO.println ""
      for l in guaranteeLines m do IO.println l
    if report.consistent then return 0
    IO.eprintln s!"internal consistency check failed: {report.check}"
    return 1

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e => usageError e
  | .ok a =>
    if a.has "help" then IO.println helpText; return 0
    if a.has "version" then
      IO.println s!"dovetail-auctions {version} (Lean {Lean.versionString})"; return 0
    match a.positional[0]? with
    | none => IO.println helpText; return 0
    | some "list" => cmdList
    | some "info" => match mechanismArg a 1 with
      | .ok m => cmdInfo m
      | .error e => usageError e
    | some "guarantees" =>
      if a.positional.size < 2 then cmdGuarantees none
      else match mechanismArg a 1 with
        | .ok m => cmdGuarantees (some m)
        | .error e => usageError e
    | some "run" => match mechanismArg a 1 with
      | .ok m => cmdRun m a
      | .error e => usageError e
    | some other => usageError s!"unknown command '{other}' (see dovetail-auctions --help)"

end DovetailAuctions.Cli
