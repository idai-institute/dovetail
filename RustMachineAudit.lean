import Dovetail.Protocol.AuditBackend
import Lean

/- keep: Isolated, compiled certificate audit. Generated/user extensions are disabled. -/
open Lean Meta

private def validate (functions : List String) (directions : List Char) : MetaM (Array Name) := do
  let mut roots := #[]
  for function in functions do
    let source := ("Generated." ++ function ++ "Source").toName
    let object := ("Generated." ++ function ++ "Object").toName
    let certificate := ("Generated." ++ function ++ "Encoding").toName
    let expected ← mkAppM `Dovetail.Protocol.RustMachine.Certificate #[← mkConstWithFreshMVarLevels source,
      ← mkConstWithFreshMVarLevels object]
    let actual ← inferType (← mkConstWithFreshMVarLevels certificate)
    unless ← isDefEq actual expected do
      throwError "Wrong encoding certificate type for {function}"
    let body := ("Generated." ++ function ++ "Body").toName
    let controls := ("Generated." ++ function ++ "Controls").toName
    let lowering := ("Generated." ++ function ++ "Lowering").toName
    let expectedLowering ← mkAppM `Dovetail.Protocol.RustMachine.LoweringCertificate #[
      ← mkConstWithFreshMVarLevels body, mkNatLit 0,
      ← mkConstWithFreshMVarLevels source, ← mkConstWithFreshMVarLevels controls]
    unless ← isDefEq (← inferType (← mkConstWithFreshMVarLevels lowering)) expectedLowering do
      throwError "Wrong source lowering certificate type for {function}"
    roots := roots ++ #[source, object, certificate,
      body, controls, lowering, ("Generated." ++ function ++ "Steps").toName,
      ("Generated." ++ function ++ "SourceSteps").toName]
  for (direction, i) in directions.zipIdx do
    let name := ("Generated.claim" ++ toString i).toName
    let request := ("Generated.request" ++ toString i).toName
    let proposition ← mkConstWithFreshMVarLevels request
    unless ← isProp proposition do
      throwError "Request {request} is not a proposition"
    let expected ← if direction = 'r' then mkAppM ``Not #[proposition] else pure proposition
    unless ← isDefEq (← inferType (← mkConstWithFreshMVarLevels name)) expected do
      throwError "Wrong claim type for {name}"
    roots := roots ++ #[request, name]
  return roots

def main (args : List String) : IO UInt32 := do
  let moduleText :: directionsText :: functions := args
    | throw <| IO.userError "usage: rust-machine-audit MODULE CLAIM_DIRECTIONS FUNCTION..."
  let directions := if directionsText = "-" then [] else directionsText.toList
  unless directions.all (fun d => d == 'p' || d == 'r') do
    throw <| IO.userError "invalid claim directions"
  if functions.isEmpty then throw <| IO.userError "no machine certificates"
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) #[{module := moduleText.toName}] {} 0
  let (roots, _, _) ← (validate functions directions).toIO
    {fileName := "<rust-machine-audit>", fileMap := default} {env := env}
  let mut state : NameSet × NameSet := ({}, {})
  for root in roots do
    match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv root).run state with
    | .error message => throw <| IO.userError message
    | .ok (_, next) => state := next
    for ax in state.2.toArray do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {root}"
  IO.println (Json.mkObj [("status", .str "accepted"),
    ("axioms", .arr (state.2.toArray.map (Json.str ∘ Name.toString))),
    ("functions", toJson functions), ("claims", toJson directions.length)]).compress
  return 0
