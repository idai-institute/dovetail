import DovetailEthereum.Ballot.ForwardSupport

/-! Composition of bounded exact execution prefixes with a gas reserve. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

/-- Composing a prefix adds its exact charge while preserving the tail's required gas reserve. -/
theorem compose_forward {program : List SFunc} {environment : Sevm}
    {before middle : Devm} {stack middleStack : List B256} {memory middleMemory : Mem}
    {entry next : SFunc} {firstCost lastCost reserve : Nat} {ending : Nat → Outcome}
    (firstRun : ∀ gas, reserve ≤ gas → ∀ outcome,
      SFunc.RunExact program environment (St middle middleStack middleMemory (gas + 0)) next outcome →
      SFunc.RunExact program environment (St before stack memory (gas + firstCost)) entry outcome)
    (lastRun : ∀ gas, reserve ≤ gas →
      SFunc.RunExact program environment (St middle middleStack middleMemory (gas + lastCost)) next (ending gas)) :
    ∀ gas, reserve ≤ gas →
      SFunc.RunExact program environment (St before stack memory (gas + (firstCost + lastCost)))
        entry (ending gas) := by
  intro gas enough
  have executed := firstRun (gas + lastCost) (by omega) (ending gas) (lastRun gas enough)
  simpa only [Nat.add_assoc, Nat.add_comm lastCost firstCost] using executed

end DovetailEthereum.Ballot
