import Dovetail

/-! Supplement Audit.lean's namespace roots with module-origin roots. This also
checks unreferenced private declarations and declarations outside the namespace.
Run: lake env lean -t0 -j2 review/DeepAuditTrust.lean -/
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked := 0
  let mut extra := 0
  let mut newlyCovered := 0
  let mut priorState : Lean.CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    if name.getRoot == `Dovetail && !info.isUnsafe then
      let (_, next) := ((Lean.CollectAxioms.collect name).run env).run priorState
      priorState := next
  let mut state : Lean.CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    let ours := match env.getModuleIdxFor? name with
      | none => false
      | some index => (env.header.moduleNames[index.toNat]!).getRoot == `Dovetail
    if ours && !info.isUnsafe then
      let (_, next) := ((Lean.CollectAxioms.collect name).run env).run state
      state := next
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      checked := checked + 1
      if name.getRoot != `Dovetail then
        extra := extra + 1
      if !priorState.visited.contains name then
        newlyCovered := newlyCovered + 1
  logInfo m!"Module-origin audit passed for {checked} safe declarations ({extra} additional roots)."
  logInfo m!"Declarations outside the previous dependency closure: {newlyCovered}."
