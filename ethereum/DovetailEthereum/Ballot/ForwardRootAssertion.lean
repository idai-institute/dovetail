import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardDecoder
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the final nonzero-root assertion. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

/-- A nonzero stored root passes the last assertion and reaches event emission. -/
theorem root_assertion_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (finalized : Bool) (wasFinalized oldC oldB oldA oldChoice oldRoot choice root : B256)
    (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork)
    (nonzero : before.getStorVal environment.currentTarget 4 ≠ 0) :
    ∃ charge, charge ≤ 2500 ∧ ∃ after,
      after.state = before.state ∧ after.logs = before.logs ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment (St after
        (abiBool finalized :: wasFinalized :: oldC :: oldB :: oldA ::
          oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + 0)) t_0583_c28 outcome →
      SFunc.RunExact cert.prog environment (St before
        (abiBool finalized :: wasFinalized :: oldC :: oldB :: oldA ::
          oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + charge)) t_0569_c27 outcome := by
  have rootFlag := B256.eqCheck_eq_zero_iff.mpr nonzero
  cases finalized
  all_goals
    refine ⟨_, ?_, _, ?_, ?_, by
      intro gas outcome continuation
      repeat
        first
        | xcontinue continuation
        | bxs
        | simp only [show Bytes.toB256 [4] = (4 : B256) from rfl, rootFlag]⟩
  all_goals first | xcost [] | simp [load_world, readStorage_logs]

end DovetailEthereum.Ballot
