import DovetailEthereum.Ballot.Jumps
import Blanc.Lift.Exact

/-! Kernel-checked control-flow recovery for the exact Solidity runtime.
These theorems connect bytecode to a structured instruction program. Registry
refinement and sufficient-gas progress are separate obligations. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc.Lift

/-- The certified runtime contains no external call-family instructions. -/
theorem no_external_calls : ProgNoExec cert.prog :=
  progNoExec_of_all (by decide +kernel)

/-- Every successful execution of the fixed runtime follows its certified program. -/
theorem runtime_lift {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code)
    (execution : Exec 0 environment before (.ok after)) :
    SProg.Run cert.prog environment before after :=
  lift_sound_noExec cert_check codeMatches no_external_calls execution

/-- An exact-gas run of the certified program gives an execution of the fixed bytes.
The premise is a run, not a gas bound or a guarantee that a call succeeds. -/
theorem runtime_realizes {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code)
    (execution : SProg.RunExact cert.prog environment before after) :
    Nonempty (Exec 0 environment before (.ok after)) :=
  lift_exact_noExec cert_check jumps_ok codeMatches no_external_calls execution

end DovetailEthereum.Ballot
