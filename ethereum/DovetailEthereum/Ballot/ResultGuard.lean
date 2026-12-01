import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Cert
import Blanc.Lift.InvWalkStep
import Blanc.Lift.WalkInvKit
import Blanc.Lift.InvWalkOps
import Blanc.ForwardStorageAccess

/-! Result validation in the recovered Solidity attestation function. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem result_guard {environment : Sevm} {before : Devm}
    {flag : B256} {stack : List B256} {memory : Mem} {gas : Nat} {segment : Seg}
    (run : SFunc.RunCut cert.prog environment [] (St before (flag :: stack) memory gas)
      t_029f_c10 segment) : flag ≠ 0 := by
  unfold t_029f_c10 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨nonzero, _, _⟩
  · unfold t_02a4_c10 at run
    winv 27 at run
    obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[36]? = some t_0278_c36 from rfl) run
    exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  · exact nonzero

set_option maxRecDepth 4096 in
/-- A successful result-validation segment requires a nonzero root and a choice
below the configured count. Both uint8 operands are the low bytes the code reads.
The caller and ABI entry bridges are separate from this segment theorem. -/
theorem attest_result_validated {environment : Sevm} {before : Devm}
    {root choice : B256} {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before (choice :: root :: stack) memory gas)
      t_0281_c9 outcome) :
    root ≠ 0 ∧
      B256.ltCheck (choice &&& 255)
        ((before.getStorVal environment.currentTarget 3 / (2 ^ 160 : Nat).toB256) &&& 255) ≠ 0 := by
  have run := execution.cut
  unfold t_0281_c9 at run
  winv 7 at run
  rcases ric_branchTo (by simp) (show cert.prog[10]? = some t_029f_c10 from rfl) run with
    ⟨rootFlag, _, run⟩ | ⟨rootFlag, _, run⟩
  · have rootNonzero : root ≠ 0 := B256.eqCheck_eq_zero_iff.mp rootFlag
    unfold t_028b_c9 at run
    winv 2 at run
    bstep run
    winv 13 at run
    have validated := result_guard run
    refine ⟨rootNonzero, ?_⟩
    simpa only [show Bytes.toB256 [3] = (3 : B256) from rfl,
      show Bytes.toB256 [255] = (255 : B256) from rfl,
      show Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat = (2 ^ 160 : Nat).toB256 from rfl,
      Blanc.B256.and_comm] using validated
  · have rootZero : root = 0 := B256.eqCheck_ne_zero_iff.mp rootFlag
    have impossible := result_guard run
    subst root
    exact (impossible rfl).elim

end DovetailEthereum.Ballot
