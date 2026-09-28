/-
The declaration replay traversal is adapted from Lean/Replay.lean:
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license; see LICENSES/Lean-Apache-2.0.txt.
Authors: Kim Morrison
-/
import Lean.Replay

/-! Recheck imported declarations, including proof bodies, using the kernel.
The traversal follows Lean's replay utility, but submits declarations directly
to Kernel.Environment.addDeclCore. Reconstructing the elaborator environment
after each addition avoids Lean 4.19's normalized-private-name collisions when
replaying declarations originating in different modules. No target initializer,
metaprogram, debug checking option, or compiler implementation is executed here. -/
open Lean
namespace Dovetail.Verification.KernelReplay
open Lean.Environment.Replay
private def kernelAdd (decl : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 decl none with
  | .ok env => modify fun state => {state with env}
  | .error error => throwKernelException error
mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
private partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info =>
        kernelAdd (Declaration.defnDecl   info)
      | .thmInfo    info =>
        kernelAdd (Declaration.thmDecl    info)
      | .axiomInfo  info =>
        kernelAdd (Declaration.axiomDecl  info)
      | .opaqueInfo info =>
        kernelAdd (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
            pure ((← read).newConstants[n]!))
        -- Make sure we are really finished with the constructors.
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        kernelAdd (Declaration.inductDecl lparams nparams types false)
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            unless (← get).env.contains ctor.name do
              throw <| IO.userError s!"Kernel did not generate constructor {ctor.name}"
      -- We postpone checking constructors,
      -- and at the end make sure they are identical
      -- to the constructors generated when we replay the inductives.
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      -- Similarly we postpone checking recursors.
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        kernelAdd (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
private partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

abbrev Constants := Std.HashMap Name ConstantInfo
private partial def collect (source : Constants) (checked : Environment)
    (name : Name) : StateT Constants IO Unit := do
  if checked.contains name || (← get).contains name then return
  let some info := source[name]? | throw <| IO.userError s!"Unknown constant {name}"
  modify (·.insert name info)
  for dependency in info.getUsedConstantsAsSet do collect source checked dependency
  if let .inductInfo info := info then
    for mutualName in info.all do collect source checked mutualName

private def isDovetailModule (name : Name) : Bool := name.getRoot == `Dovetail

private structure Source where
  constants : Constants
  checked : Environment
  preferredRoots : Array Name

private def equivalentTheorem (left right : ConstantInfo) : Bool :=
  match left, right with
  | .thmInfo left, .thmInfo right =>
      left.name == right.name && left.type == right.type &&
        left.value == right.value && left.levelParams == right.levelParams && left.all == right.all
  | _, _ => false

/-- Read one compiled dependency graph. The compacted module regions stay live
in `state`; `finalizeImport` then constructs a kernel environment only for the
non-Dovetail modules already present in that graph. This avoids importing the
same large Mathlib closure twice. -/
private def loadSource (imports : Array Import) (preferred : Option Name := none) : IO Source := do
  let (_, state) ← ImportStateM.run (importModulesCore imports)
  let mut external : ImportState := {}
  let mut constants : Constants := {}
  let mut preferredRoots := #[]
  for moduleIndex in [:state.moduleData.size] do
    let moduleName := state.moduleNames[moduleIndex]!
    let data := state.moduleData[moduleIndex]!
    if isDovetailModule moduleName then
      for info in data.constants do
        if preferred == some moduleName && !info.isUnsafe && !info.isPartial then
          preferredRoots := preferredRoots.push info.name
        if let some previous := constants[info.name]? then
          unless equivalentTheorem previous info do
            throw <| IO.userError s!"Conflicting Dovetail declaration {info.name}"
          if preferred == some moduleName then constants := constants.insert info.name info
        else
          constants := constants.insert info.name info
    else
      for imported in data.imports do
        if isDovetailModule imported.module then
          throw <| IO.userError s!"Trusted module {moduleName} imports {imported.module}"
      let some region := state.regions[moduleIndex]? |
        throw <| IO.userError s!"Missing compacted region for {moduleName}"
      external := { external with
        moduleNameSet := external.moduleNameSet.insert moduleName
        moduleNames := external.moduleNames.push moduleName
        moduleData := external.moduleData.push data
        regions := external.regions.push region }
  let externalImports := external.moduleNames.map fun module => ({module} : Import)
  let checked ← finalizeImport external externalImports {} 0 false false
  return ⟨constants, checked, preferredRoots⟩

private def replay (checked : Environment) (source constants : Constants) : IO Nat := do
  let mut remaining : NameSet := {}
  let mut count := 0
  for (name, info) in constants.toList do
    if !info.isUnsafe && !info.isPartial then
      count := count + 1
      remaining := remaining.insert name
  let _ ← StateRefT'.run (s := ({env := checked, remaining} : State)) do
    ReaderT.run (r := {newConstants := source}) do
      for name in remaining do replayConstant name
      checkPostponedConstructors
      checkPostponedRecursors
  return count

/-- Recheck complete Dovetail dependency closures from compiled module data.
Pinned non-Dovetail imports form the initial kernel environment; every requested
Dovetail declaration is added again with kernel checking enabled. -/
def check (imports : Array Import) (preferred : Name) (roots : Array Name) : IO Nat := do
  try
    let source ← loadSource imports (some preferred)
    let (_, constants) ← (roots.forM (collect source.constants source.checked)).run {}
    replay source.checked source.constants constants
  catch error =>
    throw <| IO.userError s!"Kernel replay rejected the declarations: {error}"

/-- Recheck every safe, nonpartial declaration stored in one Dovetail module,
including that module's own body for an allowed duplicate theorem. -/
def checkModule (module : Name) : IO (Array Name × Nat) := do
  try
    let source ← loadSource #[{module}] (some module)
    let (_, constants) ←
      (source.preferredRoots.forM (collect source.constants source.checked)).run {}
    return (source.preferredRoots, ← replay source.checked source.constants constants)
  catch error =>
    throw <| IO.userError s!"Kernel replay rejected module {module}: {error}"
end Dovetail.Verification.KernelReplay
