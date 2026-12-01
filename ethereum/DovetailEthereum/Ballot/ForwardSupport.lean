import DovetailEthereum.StorageForward

/-! Small proof-construction helpers for bounded execution prefixes.
The continuation types retain `gas + 0` so unification can close the accumulated
charge without guessing a value for an unconstrained gas offset. -/

namespace DovetailEthereum.Ballot

open Lean Elab Tactic Meta

/-- Apply a continuation only at its named tree, avoiding repeated unfolding of unrelated bytecode paths. -/
elab "xcontinue " hypothesis:ident : tactic => withMainContext do
  let localId ← getFVarId hypothesis
  let source := (← instantiateMVars (← inferType (mkFVar localId))).cleanupAnnotations
  let target := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let sourceArgs := source.getAppArgs
  let targetArgs := target.getAppArgs
  unless sourceArgs.size == 5 && targetArgs.size == 5 do
    throwError "xcontinue: expected exact executions"
  let sameTree := sourceArgs[3]! == targetArgs[3]! ||
    (← whnfD sourceArgs[3]!) == (← whnfD targetArgs[3]!)
  unless sameTree do
    throwError "xcontinue: this is not the continuation tree"
  let stateArgs := (← instantiateMVars targetArgs[2]!).getAppArgs
  if stateArgs.size == 4 then
    let gas := (← instantiateMVars stateArgs[3]!).getAppArgs
    if gas.size == 6 then
      let remainder ← instantiateMVars gas[5]!
      if remainder.isMVar then remainder.mvarId!.assign (mkNatLit 0)
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [Nat.add_assoc]; exact $hypothesis))

end DovetailEthereum.Ballot
