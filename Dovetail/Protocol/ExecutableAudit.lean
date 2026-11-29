import Lean.Compiler.IR.EmitUtil
import Lean

/-! Inspect native entry points before deploying them. The compiler and genuine
Lean core primitives remain trusted; non-core unsafe code and implementation
replacements are rejected, including replacements targeting a core function. -/

open Lean
namespace Dovetail.Verification.ExecutableAudit

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Lean's own libraries, whose primitives are part of the trusted runtime. -/
def isCoreModule (module : Name) : Bool :=
  module.getRoot ∈ [`Init, `Std, `Lean]

structure CodeReport where
  reachable : Nat := 0
  coreExterns : Nat := 0
  byRoot : Std.HashMap Name Nat := {}
  noIR : Array Name := #[]
  visited : NameSet := {}
  failures : Array String := #[]

/-- Walks the IR call graph from the given entry points. -/
def checkCode (env : Environment) (entryPoints : List Name) : CodeReport := Id.run do
  let mut report : CodeReport := {}
  let mut logicalSeen : NameSet := {}
  let mut logicalStack := entryPoints.toArray
  while !logicalStack.isEmpty do
    let n := logicalStack.back!
    logicalStack := logicalStack.pop
    if logicalSeen.contains n then continue
    logicalSeen := logicalSeen.insert n
    let core := (moduleOf env n).map isCoreModule |>.getD false
    if let some target := Compiler.getImplementedBy? env n then
      unless core && ((moduleOf env target).map isCoreModule |>.getD false) do
        report := { report with failures := report.failures.push s!"{n}: implemented_by replacement {target} crosses the Lean core boundary" }
    unless core do
      let dependencies := match env.find? n with
        | some (.defnInfo info) => info.value.getUsedConstants
        | some (.opaqueInfo info) => info.value.getUsedConstants
        | _ => #[]
      logicalStack := logicalStack ++ dependencies
  let mut seen : NameSet := {}
  let mut stack : Array Name := entryPoints.toArray
  for root in entryPoints do
    if (IR.findEnvDecl env root).isNone then
      report := { report with failures := report.failures.push s!"{root}: entry point has no compiled code" }
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let module := moduleOf env n
    let core := module.map isCoreModule |>.getD false
    let root := (module.getD `«unknown»).getRoot
    report := { report with reachable := report.reachable + 1,
                            byRoot := report.byRoot.insert root ((report.byRoot.getD root 0) + 1) }
    match IR.findEnvDecl env n with
    | none =>
      report := { report with noIR := report.noIR.push n }
      unless core do report := { report with failures := report.failures.push s!"{n}: reachable non-core code has no compiled code" }
    | some decl =>
      match decl with
      | .extern .. =>
        if core then report := { report with coreExterns := report.coreExterns + 1 }
        else report := { report with failures := report.failures.push s!"{n}: @[extern] outside the Lean core ({module})" }
      | .fdecl .. =>
        if let some info := env.find? n then
          if info.isUnsafe && !core then
            report := { report with failures := report.failures.push s!"{n}: unsafe definition outside the Lean core ({module})" }
      for m in IR.collectUsedDecls env [decl] do
        unless seen.contains m do stack := stack.push m
  return { report with visited := seen }

/-- Core-named modules come from the running toolchain. Returns the number
of core modules checked and the failures. -/
def checkCoreOrigin (modules : Array Name) (searchPath : SearchPath) : IO (Nat × Array String) := do
  let coreLib ← IO.FS.realPath (← getLibDir (← findSysroot))
  if searchPath.isEmpty then
    return (0, #["the Lean search path is empty, so module origins cannot be checked"])
  let mut count := 0
  let mut failures := #[]
  for module in modules do
    unless isCoreModule module do continue
    count := count + 1
    match ← searchPath.findWithExt "olean" module with
    | none => failures := failures.push s!"{module}: not found in the search path"
    | some file =>
      let real ← IO.FS.realPath file
      unless real.toString.startsWith (coreLib.toString ++ "/") do
        failures := failures.push
          s!"{module}: core-named module loaded from {file}, not from the toolchain ({coreLib})"
  return (count, failures)

end Dovetail.Verification.ExecutableAudit
