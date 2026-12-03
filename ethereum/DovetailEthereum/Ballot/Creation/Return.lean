import DovetailEthereum.Ballot.Creation.Lift
import Blanc.Lift.InvWalkOps
import Blanc.Lift.WalkSteps

/-! The actual terminal constructor instructions return the proved runtime image. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc Blanc.Lift

/-- The terminal CODECOPY and RETURN preserve storage and emit exactly the verified runtime. -/
theorem constructor_return (config : Dovetail.Ethereum.Ballot.Config)
    {environment : Sevm} {before after : Devm} {stack : List B256}
    {memory : Mem} {gas : Nat}
    (codeMatches : environment.code = inputCode config)
    (execution : SFunc.Run cert.prog environment (St before stack memory gas)
      t_032a_c9 (.halted after)) :
    after.getStor = before.getStor ∧ after.output = DovetailEthereum.Ballot.code.toList := by
  let bytes := environment.code.sliceD 825 1634 0
  have length : bytes.length = 1634 := ByteArray.length_sliceD _ _ _ _
  have nonempty : bytes ≠ [] := by intro empty; rw [empty] at length; cases length
  have copied : ((memory.write 0 bytes).read 0 1634).1 = bytes := by
    have read := Mem.read_write_zero memory nonempty
    rw [length] at read
    exact read
  have run := SFunc.Run.cut execution
  unfold t_032a_c9 at run
  winv 5 at run
  obtain ⟨_, step, run⟩ := ric_next run
  obtain ⟨_, same⟩ := ri_codecopy step
  change _ = St before ((1634 : B256) :: stack) (memory.write 0 bytes) _ at same
  subst same
  winv 1 at run
  cases run with
  | last terminal =>
      have effect := ri_return terminal
      refine ⟨funext effect.2.1, ?_⟩
      have returned := effect.1
      change after.output = ((memory.write 0 bytes).read 0 1634).1 at returned
      rw [copied] at returned
      change after.output = environment.code.sliceD 825 1634 0 at returned
      rw [codeMatches, runtime_window] at returned
      exact returned

end DovetailEthereum.Ballot.Creation
