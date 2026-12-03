import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardDecoder
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the three-address authorization guard. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem solc_address_mask (word : B256) :
    (Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]) &&& word =
      word.toAdr.toB256 := addressSlotReadWord_eq_toAdr_toB256 word

/-- A roster member passes the actual short-circuit authorization guard with bounded gas. -/
theorem authorization_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (choice root : B256) (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork)
    (member : environment.caller.toB256 = (before.getStorVal environment.currentTarget 1).toAdr.toB256 ∨
      environment.caller.toB256 = (before.getStorVal environment.currentTarget 2).toAdr.toB256 ∨
      environment.caller.toB256 = (before.getStorVal environment.currentTarget 3).toAdr.toB256) :
    ∃ charge, charge ≤ 10000 ∧ ∃ after,
      after.state = before.state ∧ after.logs = before.logs ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment (St after (choice :: root :: tail) memory (gas + 0))
        t_0281_c9 outcome →
      SFunc.RunExact cert.prog environment (St before (choice :: root :: tail) memory (gas + charge))
        t_0204_c35 outcome := by
  by_cases first : environment.caller.toB256 = (before.getStorVal environment.currentTarget 1).toAdr.toB256
  · have flag0 : B256.eqCheck environment.caller.toB256
        (before.getStorVal environment.currentTarget 1).toAdr.toB256 = 1 := by
      simp [B256.eqCheck, first]
    refine ⟨_, ?_, _, ?_, ?_, by
      intro gas outcome continuation
      repeat
        first
        | xcontinue continuation
        | bxs
        | simp only [solc_address_mask]
        | simp only [show Bytes.toB256 [1] = (1 : B256) from rfl, flag0]⟩
    all_goals first | xcost [] | simp [load_world, readStorage_logs]
  · have flag0 := B256.eqCheck_eq_zero_iff.mpr first
    by_cases second : environment.caller.toB256 = (before.getStorVal environment.currentTarget 2).toAdr.toB256
    · have flag1 : B256.eqCheck environment.caller.toB256
          (before.getStorVal environment.currentTarget 2).toAdr.toB256 = 1 := by
        simp [B256.eqCheck, second]
      refine ⟨_, ?_, _, ?_, ?_, by
        intro gas outcome continuation
        repeat
          first
          | xcontinue continuation
          | bxs
          | simp only [solc_address_mask, getStorVal_readStorage]
          | simp only [show Bytes.toB256 [1] = (1 : B256) from rfl,
          show Bytes.toB256 [2] = (2 : B256) from rfl, flag0, flag1]⟩
      all_goals first | xcost [] | simp [load_world, readStorage_logs]
    · have third := (member.resolve_left first).resolve_left second
      have flag1 := B256.eqCheck_eq_zero_iff.mpr second
      have flag2 : B256.eqCheck environment.caller.toB256
          (before.getStorVal environment.currentTarget 3).toAdr.toB256 = 1 := by
        simp [B256.eqCheck, third]
      refine ⟨_, ?_, _, ?_, ?_, by
        intro gas outcome continuation
        repeat
          first
          | xcontinue continuation
          | bxs
          | simp only [solc_address_mask, getStorVal_readStorage]
          | simp only [show Bytes.toB256 [1] = (1 : B256) from rfl,
          show Bytes.toB256 [2] = (2 : B256) from rfl,
          show Bytes.toB256 [3] = (3 : B256) from rfl, flag0, flag1, flag2]⟩
      all_goals first | xcost [] | simp [load_world, readStorage_logs]

end DovetailEthereum.Ballot
