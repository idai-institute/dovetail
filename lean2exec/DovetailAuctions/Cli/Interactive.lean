import DovetailAuctions.Cli.Output

/-! # Interactive mode (not proved)

Started when the program runs without arguments, for example from the desktop
launcher. It asks for a mechanism and its inputs, using the same text syntax as the
command-line flags, then runs exactly the same code path as `run`. -/

namespace DovetailAuctions.Cli
open Lean (Json toJson)

/-- One prompt: the input key, the question, a default, and how the answer becomes
JSON. An empty answer takes the default; an empty default means "leave out". -/
structure Prompt where
  key : String
  question : String
  default : String
  convert : String → Json := listValue

def numberPrompt (key question default : String) : Prompt :=
  { key, question, default, convert := listElement }

/-- Reads one line; `none` at end of input. -/
def ask (question default : String) : IO (Option String) := do
  IO.print (if default.isEmpty then s!"{question}: " else s!"{question} [{default}]: ")
  (← IO.getStdout).flush
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return none
  let answer := line.trimAscii.toString
  return some (if answer.isEmpty then default else answer)

/-- Asks the prompts in order; `none` at end of input. -/
def askAll (prompts : List Prompt) : IO (Option Inputs) := do
  let mut inputs : Inputs := []
  for p in prompts do
    match ← ask p.question p.default with
    | none => return none
    | some "" => pure ()
    | some answer => inputs := inputs ++ [(p.key, p.convert answer)]
  return some inputs

def presetOrFile (answer : String) (preset : String) : IO (Except String Inputs) :=
  if answer == preset then pure (.ok [("preset", .str preset)]) else readInputFile answer

/-- The questions for each mechanism. -/
def askInputs : MechanismId → IO (Option (Except String Inputs))
  | .sealed => do
    IO.println "(For the full round-by-round form with aborted prepares, use: run sealed --input FILE.)"
    let r ← askAll [
      { key := "bids", question := "Bids of bidders 0-3, each 0-3 or - to abstain", default := "3,2,0,0" },
      { key := "faults", question := "Faults in round 1 (crash, recover, delay; comma-separated; empty for none)", default := "" }]
    return r.map .ok
  | .vickrey => do
    return (← askAll [{ key := "bids", question := "Bids of bidders 0-3, each 0-3", default := "3,2,0,0" }]).map .ok
  | .procurement => do
    return (← askAll [{ key := "costs", question := "Costs of suppliers 0-2, each 0-4 or - to abstain", default := "2,1,-" }]).map .ok
  | .sponsored => do
    let r ← askAll [{ key := "values", question := "Values per click of advertisers 0-2, each 0-4 or - to abstain", default := "4,3,1" }]
    let some r := r | return none
    let some gsp ← ask "Also show generalized second-price charges? (y/n)" "n" | return none
    return some (.ok (if gsp.startsWith "y" then r ++ [("compare-gsp", .bool true)] else r))
  | .combinatorial => do
    let some answer ← ask "Preset 'scenario', or the path of a JSON input file (see `info combinatorial`)" "scenario"
      | return none
    return some (← presetOrFile answer "scenario")
  | .costSharing => do
    let some preset ← ask "Preset (infrastructure, subscription) or custom" "infrastructure" | return none
    if preset == "custom" then
      return (← askAll [
        numberPrompt "participants" "Number of participants" "3",
        numberPrompt "resources" "Number of resources" "2",
        numberPrompt "bound" "Largest allowed bid" "10",
        { key := "costs", question := "Cost of each resource, comma-separated", default := "6,4" },
        { key := "needs", question := "Resources each participant needs ('+' within, ';' between participants)", default := "0;0+1;1", convert := groupsValue },
        { key := "bids", question := "Bids of the participants, each 0 to the largest bid or - to abstain", default := "5,4,3" }]).map .ok
    let r ← askAll [{ key := "bids", question := "Bids (comma-separated; empty for the preset's bids)", default := "" }]
    return r.map fun r => .ok ([("preset", .str preset)] ++ r)
  | .bandwidth => do
    return (← askAll [{ key := "bids", question := "Bids of clients 0-1, each 0-2 or - to abstain", default := "1,1" }]).map .ok
  | .publicProject => do
    return (← askAll [{ key := "values", question := "Values of residents 0-2, each 0-4 or - to abstain", default := "3,2,1" }]).map .ok
  | .bilateral => do
    return (← askAll [numberPrompt "buyer" "Buyer's value, 0-4 or - to abstain" "3",
                      numberPrompt "seller" "Seller's value, 0-4 or - to abstain" "1"]).map .ok
  | .postedPrice => do
    return (← askAll [numberPrompt "value" "Buyer's value, 0-4" "3",
                      numberPrompt "cost" "Seller's cost, 0-4" "1"]).map .ok

def chooseMechanism (answer : String) : Option MechanismId :=
  match answer.toNat? with
  | some k => MechanismId.all[k - 1]?
  | none => MechanismId.ofKey? answer

/-- One round: choose, ask, run, print. `false` when the user quits or input ends. -/
def interactiveRound : IO Bool := do
  IO.println ""
  for (m, k) in MechanismId.all.zipIdx do
    IO.println s!"  {k + 1}. {(describe m).title}"
  let some answer ← ask "Choose a mechanism (1-10, or q to quit)" "" | return false
  if answer == "q" || answer == "quit" then return false
  let some m := chooseMechanism answer
    | IO.println s!"'{answer}' is not a mechanism number or name."; return true
  let d := describe m
  IO.println ""
  IO.println d.title
  for r in d.rules do IO.println s!"  {r}"
  IO.println ""
  let some mode ← ask "Mode (offline or online)" "offline" | return false
  if mode == "online" then
    IO.println "Online mode is not available in this version; running offline."
  else if mode != "offline" then
    IO.println s!"Unknown mode '{mode}'; running offline."
  let some inputs ← askInputs m | return false
  IO.println ""
  match inputs.bind d.run with
  | .error e => IO.println s!"Invalid input: {e}"
  | .ok report =>
    printHuman m none report
    unless report.consistent do
      IO.println s!"Internal consistency check failed: {report.check}"
  return true

partial def interactiveLoop : IO Unit := do
  if ← interactiveRound then
    let some again ← ask "\nRun another mechanism? (y/n)" "y" | return
    if again.startsWith "y" then interactiveLoop

def interactive : IO UInt32 := do
  IO.println "dovetail-auctions: auction and market mechanisms whose rules are proved in Lean."
  IO.println "Results are computed by the proved Lean functions; this menu and the printing are not proved."
  IO.println "Press Enter to accept the value in [brackets]. For scripting, run with --help."
  interactiveLoop
  IO.println ""
  IO.print "Press Enter to close this window."
  (← IO.getStdout).flush
  discard <| (← IO.getStdin).getLine
  IO.println ""
  return 0

end DovetailAuctions.Cli
