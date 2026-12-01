import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardDecoder
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the two post-write finalization computations. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem left_byte_mask (word : B256) : (255 : B256) &&& word = word &&& 255 :=
  Blanc.B256.and_comm _ _

/-- Both post-write finalization computations agree on the represented signer conjunction. -/
theorem finalized_forward (state : Dovetail.Ethereum.Ballot.State)
    (environment : Sevm) (before : Devm) (memory : Mem)
    (stack : List B256) (room : stack.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork)
    (readPacked : before.getStorVal environment.currentTarget 5 =
      (Dovetail.Ethereum.Ballot.packedResult state).toB256) :
    ∃ charge, charge ≤ 15000 ∧ ∃ after,
      after.state = before.state ∧ after.logs = before.logs ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment (St after
        (abiBool ((state.signed 0 && state.signed 1) && state.signed 2) :: stack)
        memory (gas + 0)) t_047a_c21 outcome →
      SFunc.RunExact cert.prog environment (St before stack memory (gas + charge))
        t_03fa_c17 outcome := by
  have flag0 : (Dovetail.Ethereum.Ballot.packedResult state).toB256 / 256 &&& 255 =
      abiBool (state.signed 0) := packed_signer_value state 0
  have flag1 : (Dovetail.Ethereum.Ballot.packedResult state).toB256 / 65536 &&& 255 =
      abiBool (state.signed 1) := packed_signer_value state 1
  have flag2 : (Dovetail.Ethereum.Ballot.packedResult state).toB256 / 16777216 &&& 255 =
      abiBool (state.signed 2) := packed_signer_value state 2
  cases a : state.signed 0 <;> cases b : state.signed 1 <;> cases c : state.signed 2
  all_goals
    refine ⟨_, ?_, _, ?_, ?_, by
      intro gas outcome continuation
      repeat
        first
        | xcontinue continuation
        | bxs
        | simp only [getStorVal_readStorage,
          show Bytes.toB256 [5] = (5 : B256) from rfl,
          show Bytes.toB256 [255] = (255 : B256) from rfl,
          show Bytes.toB256 [1, 0] = (256 : B256) from rfl,
          show Bytes.toB256 [1, 0, 0] = (65536 : B256) from rfl,
          show Bytes.toB256 [1, 0, 0, 0] = (16777216 : B256) from rfl,
          readPacked, left_byte_mask, flag0, flag1, flag2, a, b, c, abiBool]⟩
  all_goals first | xcost [] | simp [load_world, readStorage_logs]

end DovetailEthereum.Ballot
