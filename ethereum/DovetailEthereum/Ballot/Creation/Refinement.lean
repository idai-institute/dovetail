import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Creation.Guards
import DovetailEthereum.Ballot.Creation.Stores

/-! Complete initialization refinement for execution of the exact approved creation input. -/

namespace DovetailEthereum.Ballot.Creation

open Jaune Blanc

/-- Successful execution of the exact constructor initializes the empty approved registry
and returns the proved runtime; no endpoint storage or output is assumed. -/
theorem constructor_refinement (config : Dovetail.Ethereum.Ballot.Config)
    (environment : Sevm) (before after : Devm)
    (fork : SupportedFork environment.benvStat.fork)
    (valid : config.Valid environment.benvStat.chainId.toNat)
    (codeMatches : environment.code = inputCode config)
    (emptyStack : before.stack = []) (emptyMemory : before.memory = Mem.empty)
    (emptyStorage : before.getStor environment.currentTarget = Stor.empty)
    (execution : Exec 0 environment before (.ok after)) :
    environment.value = 0 ∧ Represents config {} environment after ∧
      after.output = DovetailEthereum.Ballot.code.toList := by
  obtain ⟨zero, _, entry⟩ := constructor_entry config codeMatches emptyStack emptyMemory execution
  obtain ⟨_, guards⟩ := constructor_guards entry
  obtain ⟨stored, output⟩ := constructor_stores config fork valid codeMatches emptyStorage guards
  refine ⟨zero, ?_, output⟩
  intro slot
  change (after.getStor environment.currentTarget).get slot = _
  rw [stored]
  exact initialStorage_represents config slot

end DovetailEthereum.Ballot.Creation
