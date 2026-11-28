import DovetailAuctions.Guarantees
import DovetailAuctions.Cli.App
import DovetailAuctions.Verify.Cli
import Lean.Compiler.IR.EmitUtil

/-! # Audit of the guarantees and of the compiled code

Building this module runs the checks below; the build fails if any fails. Both
executables need this module (`needs` in `lakefile.lean`), so building either one
runs the audit.

1. Every theorem cited in `DovetailAuctions.Guarantees` exists, is a theorem, and
   depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`
   (in particular, not on `sorryAx`).
2. Starting from `DovetailAuctions.Core.executedFunctions`, and separately from the
   program's entry point `DovetailAuctions.Cli.main`, it follows the compiled
   code (Lean IR, the representation that is translated to C) through every call.
   It fails if any reachable function is an `@[extern]` declaration,
   an `implemented_by` replacement or an `unsafe` definition outside the Lean core
   libraries (`Init`, `Std`, `Lean`). Lean core primitives are part of the trusted
   runtime and are only counted.
3. Every Dovetail function reachable from the program must also be reachable from the
   core entry points: the interface reaches the proved code only through
   `DovetailAuctions.Core`.
4. The artifact verifier (`verify-artifacts`): its theorems use only the standard
   axioms, and its compiled code, followed from `DovetailAuctions.Verify.cliMain`,
   reaches no external implementation outside the Lean core and no Dovetail or
   Mathlib code.
5. Every theorem cited for a mechanism is a statement about code that mechanism
   executes: its statement, after unfolding Dovetail definitions, mentions a
   *computed function* (not a type, a predicate, an instance or a projection) that
   is linked to the mechanism. Linked are the computed functions in the
   definitional closure of `DovetailAuctions.Core.executedFunctionsOf`, and then,
   until nothing changes, those on one side of a cited equation or `↔` whose other
   side mentions a linked one (bridges such as `Core.vickrey_spec`). Types do not
   count, because every statement about a mechanism's inputs mentions them. Theorems
   in `comparisonTheorems`, about a rule the mechanism does not run, are exempt.
6. The executed definitions, the program's entry point and the verifier's `cliMain`
   depend on no axiom other than the three standard ones (in particular, not on
   `sorryAx`), and `sorryAx` is not reachable in their compiled code.
7. The Lean core is identified by where its modules come from, not only by name:
   every imported module named `Init.*`, `Std.*` or `Lean.*` (the only modules whose
   external implementations the code walk accepts) must be resolved, through Lean's
   own search path, to the library directory of the running Lean toolchain.
8. The executables' root files, `Main.lean` and `VerifyMain.lean`, are exactly the
   one-line wrappers below, so that checks 2–6, which start from the functions
   they call, cover everything the executables run. (This module cannot import
   `Main`: the executables need this audit, so that would be a build cycle.) Lake
   tracks both files (`needs` in `lakefile.lean`), so changing either reruns
   the audit.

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

/-- Check 8: the executables' root files, verbatim. -/
def pinnedRoots : List (String × String) :=
  [("Main.lean", "import DovetailAuctions.Cli.App

/-! Entry point of `dovetail-auctions`. The interface (`DovetailAuctions.Cli`) is
not proved; every mechanism result it prints is computed by `DovetailAuctions.Core`.
`AuditGuarantees` requires this file to be exactly this wrapper. -/

def main (args : List String) : IO UInt32 := DovetailAuctions.Cli.main args
"),
   ("VerifyMain.lean", "import DovetailAuctions.Verify.Cli

/-! Root of the `verify-artifacts` executable. It uses only Lean core: no Mathlib
and no Dovetail code. `AuditGuarantees` requires this file to be exactly this
wrapper. -/

def main (args : List String) : IO UInt32 := DovetailAuctions.Verify.cliMain args
")]

def checkPinnedRoots (dir : System.FilePath) : IO (Array String) := do
  let mut failures := #[]
  for (file, expected) in pinnedRoots do
    let path := dir / file
    if !(← path.pathExists) then
      failures := failures.push s!"{path}: not found"
    else if (← IO.FS.readFile path) != expected then
      failures := failures.push s!"{path}: differs from the wrapper pinned in AuditGuarantees.lean"
  return failures

/-- Axioms outside the standard three that the given declarations depend on. -/
def checkAxioms (names : List Name) (what : String) : CoreM (Array String) := do
  let mut failures := #[]
  for n in names do
    for a in ← collectAxioms n do
      unless standardAxioms.contains a do
        failures := failures.push s!"{n}: {what} depends on axiom {a}"
  return failures

def isOurs (n : Name) : Bool := n.getRoot == `Dovetail || n.getRoot == `DovetailAuctions

/-- The Dovetail definitions that the given ones unfold to, transitively; with
`reducibleOnly`, only reducible definitions (such as `abbrev`s) are unfolded. -/
partial def unfoldClosure (env : Environment) (reducibleOnly : Bool) :
    List Name → NameSet → NameSet
  | [], acc => acc
  | n :: rest, acc =>
    if acc.contains n || !isOurs n then unfoldClosure env reducibleOnly rest acc else
    let acc := acc.insert n
    let unfold := !reducibleOnly || getReducibilityStatusCore env n == .reducible
    let next := if !unfold then [] else match env.find? n with
      | some (.defnInfo d) => d.value.getUsedConstants.toList
      | some (.opaqueInfo d) => d.value.getUsedConstants.toList
      | _ => []
    unfoldClosure env reducibleOnly (next ++ rest) acc

/-- A definition that computes something: not a type or type family (such as
`abbrev Bids := Fin 4 → Bid`), not a predicate, not an instance and not a
structure projection. -/
def isComputedFunction (env : Environment) (n : Name) : Bool :=
  let type? := match env.find? n with
    | some (.defnInfo d) => some d.type
    | some (.opaqueInfo d) => some d.type
    | _ => none
  match type? with
  | none => false
  | some type => !type.getForallBody.isSort && !Meta.isInstanceCore env n && !env.isProjectionFn n

/-- The computed Dovetail functions that the given names unfold to. -/
def computedClosure (env : Environment) (names : List Name) : List Name :=
  (unfoldClosure env false names {}).toList.filter (isComputedFunction env)

/-- The two sides of a statement `∀ …, a = b` or `∀ …, a ↔ b`. -/
def equationSides? (statement : Expr) : Option (Expr × Expr) :=
  let body := statement.getForallBody
  match body.eq? with
  | some (_, lhs, rhs) => some (lhs, rhs)
  | none => body.iff?

/-- Cited, as stated limits, for comparison with a rule the mechanism does not run.
Check 5 does not apply to them; check 1 does. -/
def comparisonTheorems : List Name :=
  [``Dovetail.Examples.UseCases.BilateralTrade.midpoint_manipulable]

/-- Check 5: every cited theorem is about code its mechanism executes. -/
def checkLinkage (env : Environment)
    (cited : MechanismId → List Name := fun m => (guarantees m).flatMap (·.theorems)) :
    Nat × Array String := Id.run do
  let mut count := 0
  let mut failures := #[]
  for m in MechanismId.all do
    -- (theorem, computed functions of its statement, of each side if it is an equation)
    let statements := (cited m).filterMap fun t => (env.find? t).map fun info =>
      let fns (e : Expr) := computedClosure env e.getUsedConstants.toList
      (t, fns info.type, (equationSides? info.type).map fun (l, r) => (fns l, fns r))
    let mut linked : NameSet := (computedClosure env (Core.executedFunctionsOf m)).foldl (·.insert ·) {}
    let mut changed := true
    while changed do
      changed := false
      for (_, _, sides) in statements do
        let some (lhs, rhs) := sides | continue
        for (known, other) in [(lhs, rhs), (rhs, lhs)] do
          if known.any linked.contains then
            for f in other do
              unless linked.contains f do
                linked := linked.insert f
                changed := true
    for t in cited m do
      count := count + 1
      if comparisonTheorems.contains t then continue
      let some (_, fns, _) := statements.find? (·.1 == t) | continue  -- reported by `checkTheorems`
      unless fns.any linked.contains do
        failures := failures.push
          s!"{t}: cited for {m.key}, but its statement mentions no function that {m.key} executes \
            or that a cited equation links to it (types do not count)"
  return (count, failures)

/-- Check 7: core-named modules come from the running toolchain. Returns the number
of core modules checked and the failures. -/
def checkCoreOrigin (modules : Array Name) (searchPath : SearchPath) : IO (Nat × Array String) := do
  let coreLib ← IO.FS.realPath (← getLibDir (← getBuildDir))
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
  let program := checkCode env [``DovetailAuctions.Cli.main]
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
  let (linked, linkFailures) := checkLinkage env
  let codeAxiomFailures ← liftCoreM <|
    checkAxioms (DovetailAuctions.Core.executedFunctions ++
      [``DovetailAuctions.Cli.main, ``DovetailAuctions.Verify.cliMain])
      "executed definition"
  let sorryFailures := ([("the core entry points", code), ("main", program), ("cliMain", verifier)].filter
    fun (_, r) => r.visited.contains ``sorryAx).map fun (what, _) => s!"sorryAx is reachable from {what}"
  let (coreModules, originFailures) ← checkCoreOrigin env.header.moduleNames (← searchPathRef.get)
  let rootFailures ← checkPinnedRoots ((System.FilePath.mk (← getFileName)).parent.getD ".")
  let failures := theoremFailures ++ code.failures ++ program.failures ++
    (bypass.map fun n => s!"{n}: Dovetail function reached from main but not through the core entry points").toArray ++
    verifierFailures ++ verifier.failures ++
    (verifierForeign.map fun n => s!"{n}: reached from verify-artifacts, which must use Lean core only").toArray ++
    linkFailures ++ codeAxiomFailures ++ sorryFailures.toArray ++ originFailures ++ rootFailures
  logInfo m!"Guarantee audit: {DovetailAuctions.citedTheorems.length} cited theorems checked \
    (axioms allowed: propext, Classical.choice, Quot.sound).\n\
    Compiled-code audit: {code.reachable} reachable functions from \
    {DovetailAuctions.Core.executedFunctions.length} entry points; \
    {code.coreExterns} Lean core runtime primitives; by library: {roots}.\n\
    Without compiled code (not callable at run time): {code.noIR.size}.\n\
    Whole program from DovetailAuctions.Cli.main: {program.reachable} reachable functions; \
    Dovetail reached only through the core: {bypass.isEmpty}.\n\
    Artifact verifier: {verifierTheorems.length} theorems checked; {verifier.reachable} reachable \
    functions from cliMain, Lean core only: {verifierForeign.isEmpty && verifier.failures.isEmpty}.\n\
    Theorem-to-code linkage: {linked} citations, each about code its mechanism executes: \
    {linkFailures.isEmpty} ({comparisonTheorems.length} cited for comparison, exempt).\n\
    Executed definitions, Cli.main and cliMain: standard axioms only: {codeAxiomFailures.isEmpty}; \
    sorryAx unreachable: {sorryFailures.isEmpty}.\n\
    Core origin: {coreModules} Init/Std/Lean modules, all from the toolchain library: \
    {originFailures.isEmpty}.\n\
    Executable root files are the pinned wrappers: {rootFailures.isEmpty}."
  unless failures.isEmpty do
    throwError m!"Audit failed:\n{"\n".intercalate failures.toList}"
