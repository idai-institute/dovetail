import DovetailAuctions.Guarantees
import Main
import DovetailAuctions.Verify.Cli
import Lean.Compiler.IR.EmitUtil

/-! # Audit of the guarantees and of the compiled code

Building this module runs two checks; the build fails if either fails.

1. Every theorem cited in `DovetailAuctions.Guarantees` exists, is a theorem, and
   depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`
   (in particular, not on `sorryAx`).
2. Starting from `DovetailAuctions.Core.executedFunctions`, and separately from the
   program's `main`, it follows the compiled
   code (Lean IR, the representation that is translated to C) through every call.
   It fails if any reachable function is an `@[extern]` declaration,
   an `implemented_by` replacement or an `unsafe` definition outside the Lean core
   libraries (`Init`, `Std`, `Lean`). Lean core primitives are part of the trusted
   runtime and are only counted.
3. Every Dovetail function reachable from `main` must also be reachable from the
   core entry points: the interface reaches the proved code only through
   `DovetailAuctions.Core`.
4. The artifact verifier (`verify-artifacts`): its theorems use only the standard
   axioms, and its compiled code, followed from `DovetailAuctions.Verify.cliMain`,
   reaches no external implementation outside the Lean core and no Dovetail or
   Mathlib code.

What this does not show: it checks declarations in the environment, not the bytes of
the generated C files (that is the job of the C manifest, plan section 7), and it
does not verify the Lean compiler itself. -/

open Lean Elab Command

namespace DovetailAuctions.Audit

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Lean's own libraries, whose primitives are part of the trusted runtime. -/
def isCoreModule (module : Name) : Bool :=
  module.getRoot ∈ [`Init, `Std, `Lean]

/-- Checks the given theorem names; returns the list of failures. -/
def checkTheorems (env : Environment) (names : List Name) : CoreM (Array String) := do
  let mut failures := #[]
  for n in names do
    match env.find? n with
    | none => failures := failures.push s!"{n}: not found"
    | some (.thmInfo _) =>
      let axioms ← collectAxioms n
      for a in axioms do
        unless standardAxioms.contains a do
          failures := failures.push s!"{n}: depends on axiom {a}"
    | some _ => failures := failures.push s!"{n}: cited as a theorem but is not a theorem"
  return failures

structure CodeReport where
  reachable : Nat := 0
  coreExterns : Nat := 0
  byRoot : Std.HashMap Name Nat := {}
  noIR : Array Name := #[]
  visited : NameSet := {}
  failures : Array String := #[]

/-- Walks the IR call graph from the given entry points. -/
def checkCode (env : Environment) (entryPoints : List Name) : CodeReport := Id.run do
  -- implemented_by targets: replacement name ↦ original declaration
  let replacements : NameMap Name := env.constants.fold (init := {}) fun acc n _ =>
    match Compiler.getImplementedBy? env n with
    | some target => acc.insert target n
    | none => acc
  let mut report : CodeReport := {}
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
    | none => report := { report with noIR := report.noIR.push n }
    | some decl =>
      match decl with
      | .extern .. =>
        if core then report := { report with coreExterns := report.coreExterns + 1 }
        else report := { report with failures := report.failures.push s!"{n}: @[extern] outside the Lean core ({module})" }
      | .fdecl .. =>
        if let some original := replacements.find? n then
          unless core do
            report := { report with failures := report.failures.push s!"{n}: implemented_by replacement for {original} outside the Lean core ({module})" }
        if let some info := env.find? n then
          if info.isUnsafe && !core then
            report := { report with failures := report.failures.push s!"{n}: unsafe definition outside the Lean core ({module})" }
      for m in IR.collectUsedDecls env [decl] do
        unless seen.contains m do stack := stack.push m
  return { report with visited := seen }

end DovetailAuctions.Audit

/-- The verifier's theorems. -/
def verifierTheorems : List Name :=
  [``DovetailAuctions.Verify.check_sound, ``DovetailAuctions.Verify.accepted_same_paths,
   ``DovetailAuctions.Verify.accepted_digest, ``DovetailAuctions.Verify.check_complete]

open DovetailAuctions.Audit in
run_cmd do
  let env ← getEnv
  let theoremFailures ← liftCoreM (checkTheorems env DovetailAuctions.citedTheorems)
  let code := checkCode env DovetailAuctions.Core.executedFunctions
  -- The whole program, from `main`: the interface must not reach external code
  -- either, and must reach Dovetail only through the core entry points.
  let program := checkCode env [`main]
  -- `f._boxed` is the compiler's boxed calling-convention wrapper of `f`.
  let covered (n : Name) : Bool := code.visited.contains n ||
    (match n with | .str p "_boxed" => code.visited.contains p | _ => false)
  let bypass := program.visited.toList.filter fun n =>
    ((moduleOf env n).map (·.getRoot == `Dovetail) |>.getD false) && !covered n
  let roots := code.byRoot.toList.map (fun (r, c) => s!"{r}: {c}") |>.mergeSort (· ≤ ·)
  let verifierFailures ← liftCoreM (checkTheorems env verifierTheorems)
  let verifier := checkCode env [``DovetailAuctions.Verify.cliMain]
  let verifierForeign := verifier.visited.toList.filter fun n =>
    ((moduleOf env n).map (fun m => m.getRoot == `Dovetail || m.getRoot == `Mathlib) |>.getD false)
  let failures := theoremFailures ++ code.failures ++ program.failures ++
    (bypass.map fun n => s!"{n}: Dovetail function reached from main but not through the core entry points").toArray ++
    verifierFailures ++ verifier.failures ++
    (verifierForeign.map fun n => s!"{n}: reached from verify-artifacts, which must use Lean core only").toArray
  logInfo m!"Guarantee audit: {DovetailAuctions.citedTheorems.length} cited theorems checked \
    (axioms allowed: propext, Classical.choice, Quot.sound).\n\
    Compiled-code audit: {code.reachable} reachable functions from \
    {DovetailAuctions.Core.executedFunctions.length} entry points; \
    {code.coreExterns} Lean core runtime primitives; by library: {roots}.\n\
    Without compiled code (not callable at run time): {code.noIR.size}.\n\
    Whole program from main: {program.reachable} reachable functions; \
    Dovetail reached only through the core: {bypass.isEmpty}.\n\
    Artifact verifier: {verifierTheorems.length} theorems checked; {verifier.reachable} reachable \
    functions from cliMain, Lean core only: {verifierForeign.isEmpty && verifier.failures.isEmpty}."
  unless failures.isEmpty do
    throwError m!"Audit failed:\n{"\n".intercalate failures.toList}"
