import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Body
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the locked-result agreement check. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem left_byte_mask (word : B256) : (255 : B256) &&& word = word &&& 255 :=
  Blanc.B256.and_comm _ _

/-- Matching stored root and choice pass the concrete agreement guard before signer writes. -/
theorem agreement_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (wasFinalized oldC oldB oldA oldChoice oldRoot choice root : B256)
    (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork)
    (rootMatches : before.getStorVal environment.currentTarget 4 = root)
    (choiceMatches : before.getStorVal environment.currentTarget 5 &&& 255 = choice &&& 255) :
    ∃ charge, charge ≤ 5000 ∧ ∃ after,
      after.state = before.state ∧ after.logs = before.logs ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment (St after
        (wasFinalized :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + 0)) t_038e_c14 outcome →
      SFunc.RunExact cert.prog environment (St before
        (wasFinalized :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + charge)) t_0335_c13 outcome := by
  refine ⟨_, ?_, _, ?_, ?_, by
    intro gas outcome continuation
    repeat
      first
      | xcontinue continuation
      | bxs
      | simp only [getStorVal_readStorage,
        show Bytes.toB256 [4] = (4 : B256) from rfl,
        show Bytes.toB256 [5] = (5 : B256) from rfl,
        show Bytes.toB256 [255] = (255 : B256) from rfl,
        left_byte_mask, rootMatches, choiceMatches, B256.eqCheck, ite_true]⟩
  all_goals first | xcost [] | simp [load_world, readStorage_logs]

end DovetailEthereum.Ballot
