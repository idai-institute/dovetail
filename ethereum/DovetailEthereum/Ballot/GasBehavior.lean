import DovetailEthereum.StorageSteps
import DovetailEthereum.GasIndependent
import DovetailEthereum.Ballot.Lift
import Blanc.HistoricalFork

/-! Gas-independent event behavior of the complete certified ballot program. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift DovetailEthereum.GasIndependent

/-- Every instruction and control-flow node of the exact runtime is admitted by the gas comparison. -/
theorem program_gas_independent : cert.prog.all treeFree = true := by decide +kernel

/-- Any two successful frames that differ only in their initial gas emit the same logs. -/
theorem runtime_logs_gas_independent {environment : Sevm} {before after other result : Devm}
    (codeMatches : environment.code = code) (_fork : SupportedFork environment.benvStat.fork)
    (same : Devm.EqModGas before other)
    (left : Exec 0 environment before (.ok after))
    (right : Exec 0 environment other (.ok result)) : after.logs = result.logs := by
  obtain ⟨entry, lookup, executed⟩ := runtime_lift codeMatches left
  obtain ⟨entry', lookup', executed'⟩ := runtime_lift codeMatches right
  have equal := Option.some.inj (lookup.symm.trans lookup')
  subst equal
  have closed : ∀ {index : Nat} {tree : SFunc}, cert.prog[index]? = some tree → treeFree tree = true := by
    intro index tree found
    exact List.all_eq_true.mp program_gas_independent tree (List.mem_of_getElem? found)
  exact run_congr closed executed (closed lookup) same executed'

end DovetailEthereum.Ballot
