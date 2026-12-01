import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Body

/-! The read-only snapshot prefix before result locking. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem load_state (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem snapshot_tail {environment : Sevm} {before : Devm}
    {flag dummy oldC oldB oldA oldChoice oldRoot choice root : B256}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: dummy :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: stack)
        memory gas) t_030d_c11 outcome) :
    BodyResult environment before.state root choice outcome := by
  have run := SFunc.Run.cut execution
  unfold t_030d_c11 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[12]? = some t_0316_c12 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_0314_c11 at run
    winv 2 at run
    exact result_lock_result fork (SFunc.RunCut.uncut run)
  · exact result_lock_result fork (SFunc.RunCut.uncut run)

/-- The attestation body reads its snapshot without changing storage, then
performs exactly result locking and the three signer updates. -/
theorem snapshot_effect {environment : Sevm} {before : Devm} {choice root : B256}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before (choice :: root :: stack) memory gas)
      t_02dc_c10 outcome) :
    BodyResult environment before.state root choice outcome := by
  have run := SFunc.Run.cut execution
  unfold t_02dc_c10 at run
  winv 2 at run
  bstep run
  winv 1 at run
  bstep run
  winv 26 at run
  rcases ric_branchTo (by simp) (show cert.prog[11]? = some t_030d_c11 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_030b_c10 at run
    winv 2 at run
    have effect := snapshot_tail fork (SFunc.RunCut.uncut run)
    simpa only [load_state] using effect
  · have effect := snapshot_tail fork (SFunc.RunCut.uncut run)
    simpa only [load_state] using effect

end DovetailEthereum.Ballot
