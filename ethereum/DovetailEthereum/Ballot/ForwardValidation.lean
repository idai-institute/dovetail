import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardDecoder
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the root and choice guards. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem left_byte_mask (word : B256) : (255 : B256) &&& word = word &&& 255 :=
  Blanc.B256.and_comm _ _

/-- A nonzero root and in-range choice pass the actual validation guards with bounded gas. -/
theorem validation_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (choice root : B256) (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork) (nonzero : root ≠ 0)
    (inRange : B256.ltCheck (choice &&& 255)
      ((before.getStorVal environment.currentTarget 3 / (2 ^ 160 : Nat).toB256) &&& 255) ≠ 0) :
    ∃ charge, charge ≤ 3000 ∧ ∃ after,
      after.state = before.state ∧ after.logs = before.logs ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment (St after (choice :: root :: tail) memory (gas + 0))
        t_02dc_c10 outcome →
      SFunc.RunExact cert.prog environment (St before (choice :: root :: tail) memory (gas + charge))
        t_0281_c9 outcome := by
  have rootFlag := B256.eqCheck_eq_zero_iff.mpr nonzero
  refine ⟨_, ?_, _, ?_, ?_, by
    intro gas outcome continuation
    repeat first | xcontinue continuation | bxs | simp only [show Bytes.toB256 [3] = (3 : B256) from rfl,
      show Bytes.toB256 [255] = (255 : B256) from rfl,
      show Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat = (2 ^ 160 : Nat).toB256 from rfl,
      left_byte_mask]⟩
  all_goals first | xcost [] | simp [load_world, readStorage_logs]

end DovetailEthereum.Ballot
