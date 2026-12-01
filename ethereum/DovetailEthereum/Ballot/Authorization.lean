import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Cert
import Blanc.Lift.InvWalkStep
import Blanc.Lift.WalkInvKit
import Blanc.Lift.InvWalkOps
import Blanc.ForwardStorageAccess

/-! Authorization extracted from the exact attestation function's initial checks.
The entry-stack/ABI bridge is a separate obligation. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem caller_match {caller : Adr} {stored : B256}
    (matchFlag : B256.eqCheck caller.toB256 (addressSlotReadWord stored) ≠ 0) :
    caller = stored.toAdr := by
  apply Adr.toB256_inj
  rw [← addressSlotReadWord_eq_toAdr_toB256]
  exact B256.eq_of_eqCheck_ne_zero matchFlag

/-- Any successful execution entering the recovered attest function authenticates
its caller against one of the three stored addresses before any storage write.
The theorem permits arbitrary argument and continuation stack contents. -/
theorem attest_entry_authorized {environment : Sevm} {before : Devm}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before stack memory gas)
      t_0204_c35 outcome) :
    ∃ slot ∈ ([1, 2, 3] : List B256),
      environment.caller = (before.getStorVal environment.currentTarget slot).toAdr := by
  have run := execution.cut
  unfold t_0204_c35 at run
  winv 2 at run
  bstep run
  winv 10 at run
  rcases ric_branchTo (by simp) (show cert.prog[8]? = some t_0227_c8 from rfl) run with
    ⟨_, _, run⟩ | ⟨matched, _, _⟩
  · unfold t_0218_c35 at run
    winv 2 at run
    bstep run
    winv 11 at run
    rcases ric_branchTo (by simp) (show cert.prog[9]? = some t_023c_c9 from rfl) run with
      ⟨_, _, run⟩ | ⟨matched, _, _⟩
    · unfold t_022d_c8 at run
      winv 2 at run
      bstep run
      winv 10 at run
      rcases ric_branch run with ⟨_, _, run⟩ | ⟨matched, _, _⟩
      · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
      · refine ⟨3, by simp, ?_⟩
        change B256.eqCheck environment.caller.toB256 (addressSlotReadWord _) ≠ 0 at matched
        simpa only [readStorage_getStorVal, show Bytes.toB256 [3] = (3 : B256) from rfl] using caller_match matched
    · refine ⟨2, by simp, ?_⟩
      change B256.eqCheck environment.caller.toB256 (addressSlotReadWord _) ≠ 0 at matched
      simpa only [readStorage_getStorVal, show Bytes.toB256 [2] = (2 : B256) from rfl] using caller_match matched
  · refine ⟨1, by simp, ?_⟩
    change B256.eqCheck environment.caller.toB256 (addressSlotReadWord _) ≠ 0 at matched
    exact caller_match matched

end DovetailEthereum.Ballot
