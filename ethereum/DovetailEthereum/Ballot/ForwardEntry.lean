import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardDecoder
import DovetailEthereum.Ballot.ProgressWords

/-! Gas-exact entry and ABI-wrapper paths for the attest selector. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

/-- The public dispatcher reaches the attest wrapper with its expected stack and memory. -/
theorem dispatch_forward (environment : Sevm) (before : Devm)
    (fork : SupportedFork environment.benvStat.fork)
    (zeroValue : environment.value = 0)
    (lengthGuard : B256.ltCheck environment.data.length.toB256 4 = 0)
    (selector : Sevm.selector environment = (0xd1143450 : B256)) :
    ∃ charge, charge ≤ 500 ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment
        (St before [0xd1143450] (Mem.empty.write 64 (128 : B256).toBytes) (gas + 0))
        t_017b_c40 outcome →
      SFunc.RunExact cert.prog environment (St before [] Mem.empty (gas + charge))
        t_0000_c0 outcome := by
  refine ⟨_, ?_, by
    intro gas outcome continuation
    bxrun
    simp only [show Bytes.toB256 [4] = (4 : B256) from rfl, lengthGuard]
    bxrun
    have selected : Sevm.dataWord environment (Bytes.toB256 [0]) >>>
        (Bytes.toB256 [224]).toNat = (0xd1143450 : B256) := selector
    rw [selected]
    repeat first | exact continuation | bxs⟩
  xcost []

end DovetailEthereum.Ballot
