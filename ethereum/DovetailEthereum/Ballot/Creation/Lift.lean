import DovetailEthereum.Ballot.Creation.Jumps
import DovetailEthereum.Ballot.Creation.Input
import DovetailEthereum.CodePrefix

/-! Control-flow recovery for actual constructor inputs, including their ABI arguments. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc.Lift

/-- The approved constructor input extends the fixed creation code without changing it. -/
theorem input_prefix (config : Dovetail.Ethereum.Ballot.Config) :
    CodePrefix code (inputCode config) := by
  simp only [CodePrefix, inputCode, List.toList_toArray]
  exact List.prefix_append _ _

/-- The instruction certificate checks for every approved argument encoding. -/
theorem input_check (config : Dovetail.Ethereum.Ballot.Config) :
    Cert.check (inputCode config) cert = true :=
  cert_check_prefix (input_prefix config) cert (by decide +kernel) cert_check

/-- Every checked jump is valid in the actual extended initcode. -/
theorem input_jumps (config : Dovetail.Ethereum.Ballot.Config) :
    Cert.jumpsOk (inputCode config) cert = true :=
  cert_jumps_prefix (input_prefix config) cert jumps_ok

/-- The complete constructor contains no external call-family instruction. -/
theorem no_external_calls : ProgNoExec cert.prog :=
  progNoExec_of_all (by decide +kernel)

/-- Actual constructor execution follows the checked structured program. -/
theorem constructor_lift (config : Dovetail.Ethereum.Ballot.Config)
    {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = inputCode config)
    (execution : Exec 0 environment before (.ok after)) :
    SProg.Run cert.prog environment before after :=
  lift_sound_noExec (input_check config) codeMatches no_external_calls execution

/-- An exact-gas structured run realizes execution of the actual constructor bytes. -/
theorem constructor_realizes (config : Dovetail.Ethereum.Ballot.Config)
    {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = inputCode config)
    (execution : SProg.RunExact cert.prog environment before after) :
    Nonempty (Exec 0 environment before (.ok after)) :=
  lift_exact_noExec (input_check config) (input_jumps config) codeMatches no_external_calls execution

end DovetailEthereum.Ballot.Creation
