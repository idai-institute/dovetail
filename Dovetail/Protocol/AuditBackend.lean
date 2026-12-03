import Dovetail.Protocol.Metadata
import Dovetail.Protocol.KernelReplay
import Dovetail.Protocol.ExecutableAudit
import Lean

/-! Isolated verifier backend. The target module is loaded as data after this
code has been compiled, so target-defined syntax, macros, delaborators and
command elaborators cannot rewrite the audit program. Module initializers are
not executed. -/
namespace Dovetail.Verification.AuditBackend
open Lean Meta
open Dovetail.Verification

private def constant (name : Name) : MetaM Expr :=
  mkConstWithFreshMVarLevels name

private def requireType (name : Name) (expected : MetaM Expr) : MetaM Unit := do
  let actual ← inferType (← constant name)
  unless ← isDefEq actual (← expected) do
    throwError "type mismatch: declaration {name} has the wrong verification type"

private def checkTypes (schema bundleName certificateName : Name)
    (assuranceName auditName : Option Name) : MetaM Unit := do
  let bundle ← constant bundleName
  requireType certificateName (mkAppM ``Certificate #[bundle])
  if schema == `v2 || schema == `v3 then
    let some assuranceName := assuranceName |
      throwError "structured assurance name is missing"
    requireType assuranceName (mkAppM ``Assurance #[bundle])
  if schema == `v3 then
    let some assuranceName := assuranceName |
      throwError "structured assurance name is missing"
    let some auditName := auditName |
      throwError "assumption audit name is missing"
    requireType auditName (mkAppM ``AssumptionAudit #[bundle])
    let audit ← constant auditName
    let attached ← mkAppM ``AssumptionAudit.assurance #[audit]
    unless ← isDefEq attached (← constant assuranceName) do
      throwError "assumption audit is attached to a different assurance record"

private def checkSpecification (specificationName bundleName : Name) : MetaM Unit := do
  let bundle ← constant bundleName
  let model ← mkAppM ``Bundle.model #[bundle]
  let requested ← mkAppM ``Specification.requirements #[← constant specificationName, model]
  let supplied ← mkAppM ``Bundle.requirements #[bundle]
  unless ← isDefEq supplied requested do
    throwError "candidate requirements do not match the trusted specification"

private def moduleFiles (env : Environment) : IO Json := do
  let files ← env.header.moduleNames.mapM fun name => do
    let path ← findOLean name
    pure (name.toString, path.toString)
  pure (toJson files)

private def checkedReport (schema moduleName bundleName : Name)
    (assuranceName auditName : Option Name) : MetaM Json := do
  let requirements ← Metadata.requirementsJson bundleName
  let mut fields := [("module", Json.str moduleName.toString),
    ("requirements", requirements), ("module_files", ← moduleFiles (← getEnv))]
  if schema == `v2 || schema == `v3 then
    let some assuranceName := assuranceName |
      throwError "structured assurance name is missing"
    let assurance ← Metadata.assuranceJson assuranceName
    fields := fields ++ [("assurance", assurance)]
  if schema == `v3 then
    let some auditName := auditName |
      throwError "assumption audit name is missing"
    let packages ← Metadata.packagesJson auditName
    fields := fields ++ [("packages", packages)]
  pure (Json.mkObj fields)

/-- Axiom dependencies recomputed from the constants themselves. Lean's own
collector is module-private and reuses per-module axiom summaries stored in an
environment extension; the target is loaded with extensions disabled, and no
summary written by a target is trusted here. Unknown constants fail closed.
The library-wide `Audit.lean` uses the same traversal. -/
partial def collectAxioms (kernel : Kernel.Environment) (name : Name) :
    StateT (NameSet × NameSet) (Except String) Unit := do
  if (← get).1.contains name then return
  modify fun (seen, axioms) => (seen.insert name, axioms)
  let visit (e : Expr) := e.getUsedConstants.forM (collectAxioms kernel)
  match kernel.find? name with
  | some (.axiomInfo v) =>
    modify fun (seen, axioms) => (seen, axioms.insert name)
    visit v.type
  | some (.defnInfo v) => visit v.type; visit v.value
  | some (.thmInfo v) => visit v.type; visit v.value
  | some (.opaqueInfo v) => visit v.type; visit v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => visit v.type
  | some (.recInfo v) => visit v.type
  | some (.inductInfo v) => visit v.type; v.ctors.forM (collectAxioms kernel)
  | none => throw s!"Unknown constant {name} reached by the axiom audit"

private def checkAxioms (env : Environment) (roots banned : Array Name) : IO (Array Name) := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let kernel := env.toKernelEnv
  let mut state : NameSet × NameSet := ({}, {})
  for root in roots do
    match ((collectAxioms kernel root).run state) with
    | .error message => throw <| IO.userError message
    | .ok (_, nextState) => state := nextState
    for ax in state.2 do
      unless allowed.contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {root}"
      if banned.contains ax then
        throw <| IO.userError s!"Banned logical axiom {ax} in {root}"
  pure state.2.toArray

private def usage : String :=
  "usage: dovetail-audit --module MODULE | --replay MODULE ROOT ... | --specification MODULE DECL | SCHEMA MODULE BUNDLE CERTIFICATE ASSURANCE|- AUDIT|- [--specification MODULE DECL] [BANNED_AXIOM ...]"

private def replayRoots (moduleName : Name) (rootTexts : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let checked ← KernelReplay.check
    #[{ module := `Dovetail.Protocol.Metadata }, { module := moduleName }]
    moduleName
    (rootTexts.toArray.map String.toName)
  IO.println <| (Json.mkObj [("status", .str "verified"),
    ("kernel_checked_declarations", toJson checked)]).compress
  pure 0

def run (args : List String) : IO UInt32 := do
  if let "--code" :: moduleText :: rootTexts := args then
    unless !rootTexts.isEmpty do throw <| IO.userError "compiled entry points are required"
    initSearchPath (← findSysroot)
    let env ← importModules (loadExts := false) #[{ module := moduleText.toName }] {} 0
    let roots := rootTexts.map String.toName
    let code := ExecutableAudit.checkCode env roots
    let (coreModules, originFailures) ← ExecutableAudit.checkCoreOrigin env.header.moduleNames (← searchPathRef.get)
    let failures := code.failures ++ originFailures
    unless failures.isEmpty do throw <| IO.userError (String.intercalate "\n" failures.toList)
    let axioms ← checkAxioms env roots.toArray #[]
    IO.println <| (Json.mkObj [("status", .str "verified"), ("reachable", toJson code.reachable),
      ("core_externs", toJson code.coreExterns), ("core_modules", toJson coreModules),
      ("axioms", toJson (axioms.map Name.toString)),
      ("missing_ir", toJson (code.noIR.map Name.toString)),
      ("roots", toJson rootTexts)]).compress
    return 0
  if let ["--claim", moduleText, declarationText, expectedText] := args then
    initSearchPath (← findSysroot)
    let moduleName := moduleText.toName
    unless moduleName.getRoot == `Dovetail do throw <| IO.userError "claim module must use Dovetail namespace"
    let env ← importModules (loadExts := false) #[{ module := moduleName }] {} 0
    let declarationName := declarationText.toName
    let expectedName := expectedText.toName
    unless (env.find? declarationName).any (fun info => match info with | .thmInfo _ => true | _ => false) do
      throw <| IO.userError "candidate claim must be a theorem"
    let (_, _, _) ← (do
      let expected ← constant expectedName
      unless ← isProp expected do throwError "sealed requirement must be a proposition"
      requireType declarationName (pure expected)
      : MetaM Unit).toIO { fileName := "<sealed-claim>", fileMap := default } { env := env }
    let (_, checked) ← KernelReplay.checkModule moduleName
    let axioms ← checkAxioms env #[declarationName, expectedName] #[]
    IO.println <| (Json.mkObj [("status", .str "verified"), ("claim", toJson declarationText),
      ("sealed_requirement", toJson expectedText), ("kernel_checked_declarations", toJson checked),
      ("axioms", toJson (axioms.map Name.toString))]).compress
    return 0
  if let ["--module-strict", moduleText] := args then
    initSearchPath (← findSysroot)
    let moduleName := moduleText.toName
    unless moduleName.getRoot == `Dovetail do
      throw <| IO.userError "untrusted modules must use the Dovetail namespace"
    let (roots, checked) ← KernelReplay.checkModule moduleName
    unless !roots.isEmpty do throw <| IO.userError "module has no replayed declarations"
    let env ← importModules (loadExts := false) #[{ module := moduleName }] {} 0
    let axioms ← checkAxioms env roots #[]
    IO.println <| (Json.mkObj [("status", .str "verified"),
      ("module", .str moduleName.toString),
      ("module_roots", toJson roots.size),
      ("kernel_checked_declarations", toJson checked),
      ("axioms", toJson (axioms.map Name.toString)),
      ("roots", toJson (roots.map Name.toString))]).compress
    return 0
  if let ["--specification", moduleText, specificationText] := args then
    initSearchPath (← findSysroot)
    let moduleName := moduleText.toName
    let env ← importModules (loadExts := false)
      #[{ module := `Dovetail.Protocol.Metadata }, { module := moduleName }] {} 0
    let specificationName := specificationText.toName
    let (_, _, _) ← (do
      let type ← whnf (← inferType (← constant specificationName))
      unless type.getAppFn.isConstOf ``Specification do
        throwError "expected a Verification.Specification declaration"
      : MetaM Unit).toIO { fileName := "<dovetail-specification>", fileMap := default } { env := env }
    let _ ← checkAxioms env #[specificationName] #[]
    IO.println <| (Json.mkObj [("module_files", ← moduleFiles env)]).compress
    return 0
  if let ["--module", moduleText] := args then
    initSearchPath (← findSysroot)
    let moduleName := moduleText.toName
    let (roots, checked) ← KernelReplay.checkModule moduleName
    IO.println <| (Json.mkObj [("status", .str "verified"),
      ("module", .str moduleName.toString),
      ("module_roots", toJson roots.size),
      ("kernel_checked_declarations", toJson checked),
      ("roots", toJson (roots.map Name.toString))]).compress
    return 0
  if let "--replay" :: moduleText :: roots := args then
    unless !roots.isEmpty do throw <| IO.userError usage
    return ← replayRoots moduleText.toName roots
  let schemaText :: moduleText :: bundleText :: certificateText :: assuranceText :: auditText :: options := args
    | throw <| IO.userError usage
  let (specification, bannedTexts) := match options with
    | "--specification" :: module :: name :: rest => (some (module.toName, name.toName), rest)
    | rest => (none, rest)
  if options.head? == some "--specification" && specification.isNone then
    throw <| IO.userError usage
  let specificationName := specification.map Prod.snd
  let schema := schemaText.toName
  unless #[`v1, `v2, `v3].contains schema do
    throw <| IO.userError usage
  initSearchPath (← findSysroot)
  let moduleName := moduleText.toName
  let env ← importModules (loadExts := false)
    #[{ module := `Dovetail.Protocol.Metadata }, { module := moduleName }] {} 0
  if let some (requestModule, _) := specification then
    unless env.header.moduleNames.contains requestModule do
      throw <| IO.userError "candidate does not import the sealed specification module"
  let bundleName := bundleText.toName
  let certificateName := certificateText.toName
  let assuranceName := if assuranceText == "-" then none else some assuranceText.toName
  let auditName := if auditText == "-" then none else some auditText.toName
  let roots := #[certificateName, bundleName] ++ assuranceName.toArray ++ auditName.toArray ++ specificationName.toArray
  let (_, _, _) ← (checkTypes schema bundleName certificateName assuranceName auditName).toIO
    { fileName := "<dovetail-audit>", fileMap := default } { env := env }
  if let some name := specificationName then
    let (_, _, _) ← (checkSpecification name bundleName).toIO
      { fileName := "<dovetail-specification>", fileMap := default } { env := env }
  let axioms ← checkAxioms env roots (bannedTexts.toArray.map String.toName)
  let (report, _, _) ← (checkedReport schema moduleName bundleName assuranceName auditName).toIO
    { fileName := "<dovetail-audit>", fileMap := default } { env := env }
  let report := report.setObjVal! "axioms" (.arr (axioms.map (Json.str ∘ Name.toString)))
  IO.println report.compress
  pure 0

end Dovetail.Verification.AuditBackend
