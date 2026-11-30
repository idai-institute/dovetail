import Dovetail.Protocol.KernelReplay
import AxiomAudit
import DovetailEthereum.ClaimBindings

/-! Isolated proof-body replay for the pinned Ethereum backend. Target modules
are loaded as data with extensions disabled; their initializers are not run.
The output verifies a module, not a complete registry-refinement claim. -/

namespace DovetailEthereum.Replay

open Lean Meta

private def scope : Array Name := #[`Dovetail, `DovetailEthereum, `Blanc, `Jaune]

private def checkedName (text : String) : IO Name := do
  unless text.length ≤ 240 && (text.splitOn ".").all
      (fun part => !part.isEmpty && part.toList.all (fun c => c.isAlphanum || c == '_')) do
    throw <| IO.userError "invalid module name"
  let name := text.toName
  unless scope.contains name.getRoot do
    throw <| IO.userError "module is outside the fixed replay scope"
  return name

private def artifactBytes (hex : String) : IO (List UInt8) := do
  let chars := hex.toList.toArray
  unless chars.size > 0 && chars.size % 2 == 0 && chars.size ≤ 49152 do
    throw <| IO.userError "expected artifact must be nonempty EVM-sized hex"
  let digit (c : Char) : IO Nat := do
    if '0' ≤ c && c ≤ '9' then return c.toNat - '0'.toNat
    if 'a' ≤ c && c ≤ 'f' then return c.toNat - 'a'.toNat + 10
    throw <| IO.userError "expected artifact must use lowercase hex"
  let mut bytes : Array UInt8 := #[]
  for i in [:chars.size / 2] do
    bytes := bytes.push (UInt8.ofNat (16 * (← digit chars[2 * i]!) + (← digit chars[2 * i + 1]!)))
  return bytes.toList

private def bindCode (constant : Name) (bytes : List UInt8) : MetaM Unit :=
    withOptions (fun options => options.set `maxRecDepth (4096 : Nat)) do
  let actual ← mkConstWithFreshMVarLevels constant
  unless ← isDefEq actual (mkApp (mkConst ``ByteArray.mk) (toExpr bytes.toArray)) do
    throwError "proved code bytes differ from the requested artifact"

/-- Inventory compiled dependencies, replay one module, or bind an artifact literal.
A single-module result trusts its imports for that invocation. The orchestrator
must replay every in-scope dependency in order and bind all results to unchanged
compiled files; this command alone issues no complete-graph verdict. -/
def run (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let ["--inventory", text] := args then
    let moduleName ← checkedName text
    let rows ← Dovetail.Verification.KernelReplay.moduleInventory scope moduleName
    let rows := rows.map fun (name, path, imports) => Json.mkObj [
      ("module", .str name.toString), ("file", .str path.toString),
      ("imports", toJson (imports.map Name.toString))]
    IO.println <| (Json.mkObj [("status", .str "inventory"),
      ("replay_scope", toJson (scope.map Name.toString)), ("modules", .arr rows)]).compress
    return 0
  if let [mode, text, hex] := args then
    if mode == "--bind-runtime" || mode == "--bind-creation" then
      let moduleName ← checkedName text
      let bytes ← artifactBytes hex
      let constant := if mode == "--bind-runtime" then `DovetailEthereum.Ballot.code
        else `DovetailEthereum.Ballot.Creation.code
      let env ← importModules (loadExts := false) #[{module := moduleName}] {} 0
      let (_, _, _) ← (bindCode constant bytes).toIO
        {fileName := "<ethereum-artifact>", fileMap := default} {env := env}
      IO.println <| (Json.mkObj [("status", .str (if mode == "--bind-runtime" then "runtime-bound" else "creation-bound")),
        ("module", .str moduleName.toString), ("bytes", toJson bytes.length)]).compress
      return 0
  if let "--claims" :: text :: names := args then
    let moduleName ← checkedName text
    let claims ← names.toArray.mapM checkedName
    let env ← importModules (loadExts := false) #[{module := moduleName}] {} 0
    match DovetailEthereum.ClaimBindings.inventory env scope claims with
    | .error message => throw (IO.userError message)
    | .ok report => IO.println report.compress
    return 0
  if let ["--axioms", text] := args then
    let moduleName ← checkedName text
    let env ← importModules (loadExts := false) #[{module := moduleName}] {} 0
    let (data, _region) ← readModuleData (← findOLean moduleName)
    unless !data.isModule do
      throw <| IO.userError "module-system private declarations require a different audit"
    let roots := data.constants.filterMap fun info =>
      if !info.isUnsafe && !info.isPartial then some info.name else none
    let (axioms, missing, visited) := Jaune.AxiomAudit.walkMany env roots
    unless missing.isEmpty do
      throw <| IO.userError s!"axiom walk reached missing declarations: {missing.toArray}"
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throw <| IO.userError s!"unexpected axiom: {axiomName}"
    IO.println <| (Json.mkObj [
      ("status", .str "audited-module"), ("module", .str moduleName.toString),
      ("axiom_walk_declarations", toJson visited),
      ("axioms", toJson (axioms.toArray.map Name.toString)),
      ("roots", toJson (roots.map Name.toString)),
      ("complete_registry_refinement", .bool false)]).compress
    return 0
  let ["--single", text] := args |
    throw <| IO.userError "usage: dovetail-evm-audit --inventory MODULE | --single MODULE | --axioms MODULE | --bind-runtime MODULE HEX | --bind-creation MODULE HEX | --claims MODULE THEOREM..."
  let moduleName ← checkedName text
  let (roots, checked) ← Dovetail.Verification.KernelReplay.checkSingleModule moduleName
  IO.println <| (Json.mkObj [
    ("status", .str "replayed-module"), ("module", .str moduleName.toString),
    ("kernel_checked_declarations", toJson checked),
    ("roots", toJson (roots.map Name.toString)),
    ("imports_require_replay", .bool true),
    ("axioms_require_audit", .bool true),
    ("complete_registry_refinement", .bool false)]).compress
  return 0

end DovetailEthereum.Replay

/-- Run the isolated Ethereum proof-module verifier. -/
def main (args : List String) : IO UInt32 := DovetailEthereum.Replay.run args
