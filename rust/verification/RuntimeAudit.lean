import Lean

open Lean

-- keep: Load compiled declarations without running extraction-module extensions.
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) #[{module := `RuntimeProof}] {} 0
  let mut results := #[]
  for root in #[`ExpressionProof.eval_correct, `RuntimeProof.step_success, `RuntimeProof.run_correct] do
    match env.find? root with
    | some (.thmInfo _) => pure ()
    | _ => throw <| IO.userError s!"Missing runtime theorem: {root}"
    let (axioms, _) ← (collectAxioms root : CoreM (Array Name)).toIO
      {fileName := "<runtime-audit>", fileMap := default} {env := env}
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"Unexpected axiom: {ax}"
    results := results.push (Json.mkObj [("theorem", .str root.toString),
      ("axioms", .arr (axioms.map (Json.str ∘ Name.toString)))])
  IO.println (Json.mkObj [("status", .str "accepted"),
    ("theorems", .arr results)]).compress
