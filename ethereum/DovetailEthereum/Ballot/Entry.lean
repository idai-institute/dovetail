import DovetailEthereum.Ballot.Lift
import Blanc.Lift.InvWalkWorld
import Blanc.Lift.InvWalkOps
import Blanc.Lift.WalkInvKit
import Jaune.WordFacts

/-! Properties obtained directly from the runtime's executed entry guard. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc.Lift

/-- A successful frame running the exact ballot bytes cannot carry Ether.
This is a property of bytecode execution, independent of a Solidity assertion. -/
theorem runtime_requires_zero_value {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (execution : Exec 0 environment before (.ok after)) : environment.value = 0 := by
  obtain ⟨entry, lookup, execution⟩ := runtime_lift codeMatches execution
  have entryEq : entry = t_0000_c0 := Option.some.inj (lookup.symm.trans rfl)
  subst entry
  have run := SFunc.Run.cut execution
  rw [St.self emptyStack rfl] at run
  unfold t_0000_c0 at run
  winv 7 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨nonzero, _, _⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  · exact B256.eq_of_eqCheck_ne_zero nonzero

end DovetailEthereum.Ballot
