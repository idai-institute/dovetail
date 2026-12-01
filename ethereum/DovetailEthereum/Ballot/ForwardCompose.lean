import DovetailEthereum.Ballot.ForwardSupport

/-! Composition retains both charged and returned gas across execution prefixes. -/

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

/-- A storage prefix adds its charge and passes any state-gas credit to the tail's final gas. -/
theorem compose_credited {program : List SFunc} {environment : Sevm}
    {before middle : Devm} {stack middleStack : List B256} {memory middleMemory : Mem}
    {entry next : SFunc} {firstCost firstCredit lastCost reserve : Nat} {ending : Nat → Outcome}
    (firstRun : ∀ gas, reserve ≤ gas → ∀ outcome,
      SFunc.RunExact program environment (St middle middleStack middleMemory (gas + firstCredit)) next outcome →
      SFunc.RunExact program environment (St before stack memory (gas + firstCost)) entry outcome)
    (lastRun : ∀ gas, reserve ≤ gas →
      SFunc.RunExact program environment (St middle middleStack middleMemory (gas + lastCost)) next (ending gas)) :
    ∀ gas, reserve ≤ gas →
      SFunc.RunExact program environment (St before stack memory (gas + (firstCost + lastCost)))
        entry (ending (gas + firstCredit)) := by
  intro gas enough
  have tail := lastRun (gas + firstCredit) (by omega)
  have aligned : (gas + firstCredit) + lastCost = (gas + lastCost) + firstCredit := by omega
  rw [aligned] at tail
  have executed := firstRun (gas + lastCost) (by omega) (ending (gas + firstCredit)) tail
  simpa only [Nat.add_assoc, Nat.add_comm lastCost firstCost] using executed

end DovetailEthereum.Ballot
