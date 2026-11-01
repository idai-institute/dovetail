/-
The declaration replay traversal is adapted from Lean/Replay.lean:
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license; see LICENSES/Lean-Apache-2.0.txt.
Authors: Kim Morrison
-/
import Lean.Replay

/-! Recheck imported declarations, including proof bodies, using the kernel.
The traversal follows Lean's replay utility and submits every declaration to
`Kernel.Environment.addDeclCore` with checking enabled. Unlike the upstream
utility, a theorem is never skipped because a same-named theorem with the same
type is already present: duplicates are resolved before replay only when their
proof values are identical. No target initializer, metaprogram, debug checking
option, or compiler implementation is executed here.

Dovetail modules are read directly from their `.olean` files; they are not
`module`-system files, so the main data part holds every declaration, private
helpers included. Only the pinned non-Dovetail imports are loaded as a trusted
environment, once. -/
open Lean
namespace Dovetail.Verification.KernelReplay

/-! ## Replay traversal (vendored; upstream helpers are module-private) -/

private structure Context where
  newConstants : Std.HashMap Name ConstantInfo

private structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

private abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
private def isTodo (name : Name) : M Bool := do
  if (← get).remaining.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

private def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Kernel-check one declaration. The kernel entry point has no unchecked mode. -/
private def kernelAdd (decl : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 0 decl (cancelTk? := none) with
  | .ok env => modify fun state => { state with env }
  | .error error => throwKernelException error

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

Then construct the `Declaration` from its stored `ConstantInfo`,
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
            unless ((← get).env.find? ctor.name).isSome do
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
        -- `Quot.lift` and `Quot.ind` mention `Eq`, which must be present first.
        replayConstant `Eq
        kernelAdd (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
private partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/-- Postponed constructors must equal those the kernel generated for their inductive. -/
private def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/-- Postponed recursors must equal those the kernel generated for their inductive. -/
private def checkPostponedRecursors : M Unit := do
  for rec in (← get).postponedRecursors do
    match (← get).env.find? rec, (← read).newConstants[rec]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {rec}"
    | _, _ => throw <| IO.userError s!"No such recursor {rec}"

/-! ## Loading the Dovetail dependency graph -/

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

private structure Graph where
  /-- Dovetail modules in discovery order, with their complete module data. -/
  dovetail : Array (Name × ModuleData) := #[]
  seen : NameSet := {}
  /-- Non-Dovetail modules imported directly by a root or a Dovetail module. -/
  external : Array Name := #[]
  externalSeen : NameSet := {}

/-- Walk the Dovetail part of the import graph, reading each module's own
`.olean`. The compacted regions are intentionally never freed: the returned
constants point into them. -/
private partial def visit (module : Name) : StateT Graph IO Unit := do
  if !isDovetailModule module then
    unless (← get).externalSeen.contains module do
      modify fun g => { g with external := g.external.push module,
                               externalSeen := g.externalSeen.insert module }
    return
  if (← get).seen.contains module then return
  modify fun g => { g with seen := g.seen.insert module }
  let (data, _region) ← readModuleData (← findOLean module)
  if data.isModule then
    throw <| IO.userError
      s!"{module} is a `module`-system file; its private declarations are not in the main \
        .olean, so this replay would be incomplete"
  for imported in data.imports do visit imported.module
  modify fun g => { g with dovetail := g.dovetail.push (module, data) }

/-- Read the compiled dependency graph of `imports`. The trusted kernel
environment is built only from the non-Dovetail modules that the graph imports;
it must not itself contain any Dovetail module. -/
private def loadSource (imports : Array Import) (preferred : Option Name := none) : IO Source := do
  let (_, graph) ← (imports.forM fun i => visit i.module).run {}
  let mut constants : Constants := {}
  let mut preferredRoots := #[]
  for (moduleName, data) in graph.dovetail do
    for info in data.constants do
      if preferred == some moduleName && !info.isUnsafe && !info.isPartial then
        preferredRoots := preferredRoots.push info.name
      if let some previous := constants[info.name]? then
        unless equivalentTheorem previous info do
          throw <| IO.userError s!"Conflicting Dovetail declaration {info.name}"
        if preferred == some moduleName then constants := constants.insert info.name info
      else
        constants := constants.insert info.name info
  let externalImports := graph.external.map fun module => ({module} : Import)
  let checked ← importModules externalImports {} (trustLevel := 0) (loadExts := false)
  for moduleName in checked.header.moduleNames do
    if isDovetailModule moduleName then
      throw <| IO.userError s!"A trusted import transitively imports {moduleName}"
  return ⟨constants, checked, preferredRoots⟩

private def replay (checked : Environment) (source constants : Constants) : IO Nat := do
  let mut remaining : NameSet := {}
  let mut count := 0
  for (name, info) in constants.toList do
    if !info.isUnsafe && !info.isPartial then
      count := count + 1
      remaining := remaining.insert name
  let _ ← StateRefT'.run (s := ({env := checked.toKernelEnv, remaining} : State)) do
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
