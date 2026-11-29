import Lean

/-! # Import closure of the executable

Usage (from `lean2exec/`): `lake env lean --run scripts/closure.lean Main`

Prints one line per module in the transitive import closure of the given root
module, dependencies before dependents: the module name, a tab, and the path of
the `.olean` file Lean's search path resolves it to. `c_manifest.py` uses this list
to decide which generated C files belong to the executable, and checks it against
the objects Lake actually linked. The list comes from Lean's own module headers
and search path, not from Lake.

Only the header (the import list) of each `.olean` is used. The files are mapped,
not imported as an environment, which keeps memory small: importing the whole
closure needs about 1.8 GiB. -/

open Lean

/-- The imports recorded in a module's `.olean` header. The region is not freed:
the returned names point into it. -/
unsafe def importsOfUnsafe (olean : System.FilePath) : IO (Array Name) := do
  let (data, _region) ← readModuleData olean
  return data.imports.map (·.module)

@[implemented_by importsOfUnsafe]
opaque importsOf (olean : System.FilePath) : IO (Array Name)

structure Walk where
  seen : NameSet := {}
  order : Array (Name × System.FilePath) := #[]

partial def visit (name : Name) : StateT Walk IO Unit := do
  if (← get).seen.contains name then return
  modify fun w => { w with seen := w.seen.insert name }
  let olean ← findOLean name
  unless ← olean.pathExists do throw (IO.userError s!"cannot resolve module {name}")
  for dep in ← importsOf olean do visit dep
  modify fun w => { w with order := w.order.push (name, olean) }

def main (args : List String) : IO UInt32 := do
  let [root] := args
    | IO.eprintln "usage: lean --run closure.lean <root module>"; return 2
  initSearchPath (← findSysroot)
  let localLib ← IO.FS.realPath ".lake/build/lib/lean"
  let rootFile := localLib / ((root.replace "." "/") ++ ".olean")
  unless ← rootFile.pathExists do
    throw (IO.userError s!"root module must be built in this package: {rootFile}")
  -- keep: Dependencies can also export Main. The manifest must start from the
  -- executable's own module, regardless of the inherited search-path order.
  searchPathRef.modify (localLib :: ·)
  let ((), w) ← (visit root.toName).run {}
  for (name, olean) in w.order do
    IO.println s!"{name}\t{olean}"
  return 0
