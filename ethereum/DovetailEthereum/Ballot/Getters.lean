import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.GetterDispatch
import DovetailEthereum.Ballot.GetterLeaves
import DovetailEthereum.Ballot.GetterFinalized
import DovetailEthereum.Ballot.Arbitrary

/-! Full public getter correctness, from selector dispatch through ABI return bytes. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

/-- Every recovered getter entry returns the exact ABI encoding of its model value. -/
theorem getter_entry_value (getter : Getter)
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (chain : Nat) (valid : config.Valid chain)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) getter.entry (.halted after)) :
    after.output = (getter.value config state).toBytes := by
  cases getter with
  | participant index =>
      fin_cases index
      · exact participant_0_getter config state chain valid fork represented layout execution
      · exact participant_1_getter config state chain valid fork represented layout execution
      · exact participant_2_getter config state chain valid fork represented layout execution
  | specification => exact specification_getter config state fork represented layout execution
  | choices => exact choices_getter config state chain valid fork represented layout execution
  | root => exact root_getter config state fork represented layout execution
  | winningChoice => exact winning_choice_getter config state fork represented layout execution
  | signed index =>
      fin_cases index
      · exact signed_0_getter config state fork represented layout execution
      · exact signed_1_getter config state fork represented layout execution
      · exact signed_2_getter config state fork represented layout execution
  | finalized => exact finalized_getter config state fork represented layout execution

/-- Every successful public getter returns exactly its model value and preserves all accounts.
The theorem covers actual bytecode dispatch, storage reads and complete ABI output. -/
theorem getter_refinement (getter : Getter)
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (environment : Sevm) (before after : Devm)
    (configured : ∃ chain, config.Valid chain) (fork : SupportedFork environment.benvStat.fork)
    (frame : FrameStart before) (represented : Represents config state environment before)
    (codeMatches : environment.code = code)
    (selector : Sevm.selector environment = getter.selector)
    (execution : Exec 0 environment before (.ok after)) :
    after.output = (getter.value config state).toBytes ∧ after.state = before.state := by
  obtain ⟨chain, valid⟩ := configured
  obtain ⟨_, run⟩ := getter_dispatch getter codeMatches frame.1 selector execution
  rw [frame.2.1] at run
  refine ⟨getter_entry_value getter config state chain valid fork represented (FpM.init 128) run, ?_⟩
  apply runtime_other_preserves_state codeMatches frame.1 _ execution
  rw [selector]
  exact getter.selector_ne_attest

end DovetailEthereum.Ballot
