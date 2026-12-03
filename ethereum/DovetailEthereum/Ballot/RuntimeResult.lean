import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Internal
import DovetailEthereum.Ballot.Decoder
import DovetailEthereum.Ballot.Dynamic

/-! Public runtime composition through the dispatcher, ABI and return wrapper. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

/-- Every successful public attest frame has the validated result and exact
persistent effects of the internal body, measured against its initial world. -/
theorem runtime_attest_result {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (fork : SupportedFork environment.benvStat.fork)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) :
    environment.isStatic = false ∧
    InternalResult environment before.state (Sevm.dataWord environment 4)
      (Sevm.dataWord environment 36) (.halted after) := by
  obtain ⟨_, run⟩ := attest_dispatch codeMatches emptyStack selector execution
  have run := SFunc.Run.cut run
  unfold t_017b_c40 at run
  winv 6 at run
  obtain ⟨_, decoded | halted⟩ := ric_call
    (show cert.prog[34]? = some t_0616_c34 from rfl) run
  · obtain ⟨middle, decoded, run⟩ := decoded
    obtain ⟨_, state, _⟩ := decode_attestation decoded
    cases state
    unfold t_0189_c40 at run
    winv 2 at run
    obtain ⟨_, returned | halted⟩ := ric_call
      (show cert.prog[35]? = some t_0204_c35 from rfl) run
    · obtain ⟨middle, body, tail⟩ := returned
      refine ⟨attest_internal_nonstatic body, ?_⟩
      have result := attest_internal_result fork body
      have unchanged := SFunc.Run.state_of_silent (S := [])
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (SFunc.RunCut.uncut tail)
      obtain ⟨nonzero, inRange, compatible, effect⟩ := result
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [show Bytes.toB256 [4] = (4 : B256) from rfl] using nonzero
      · simpa only [show Bytes.toB256 [4] = (4 : B256) from rfl,
          show (4 : B256) + 32 = (36 : B256) from rfl] using inRange
      · simpa only [show Bytes.toB256 [4] = (4 : B256) from rfl,
          show (4 : B256) + 32 = (36 : B256) from rfl] using compatible
      · exact unchanged.trans effect
    · obtain ⟨_, body, ends⟩ := halted
      cases ends
      refine ⟨attest_internal_nonstatic body, ?_⟩
      simpa only [show Bytes.toB256 [4] = (4 : B256) from rfl,
        show (4 : B256) + 32 = (36 : B256) from rfl] using attest_internal_result fork body
  · obtain ⟨_, decoded, _⟩ := halted
    obtain ⟨_, impossible, _⟩ := decode_attestation decoded
    cases impossible

end DovetailEthereum.Ballot
