import DovetailEthereum.StorageSteps
import Blanc.Lift.WalkCost

/-! Exact storage charges include spills and return credited state gas to the continuation. -/

namespace DovetailEthereum

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

/-- Gas drawn from the execution budget by one storage write. -/
def writeCharge (environment : Sevm) (before : Devm) (key value : B256) : Nat :=
  match environment.benvStat.rules.stateGas with
  | none => sstoreCost environment before key value
  | some state => sstoreTotalA state environment before key value

/-- State-gas credit returned to the execution budget by one storage write. -/
def writeCredit (environment : Sevm) (before : Devm) (key value : B256) : Nat :=
  match environment.benvStat.rules.stateGas with
  | none => 0
  | some state => sstoreRepayA state environment before key value

/-- Every supported write draws at most 110,020 execution gas, including state-gas spill. -/
theorem writeCharge_le (environment : Sevm) (before : Devm) (key value : B256)
    (fork : SupportedFork environment.benvStat.fork) :
    writeCharge environment before key value ≤ 110020 := by
  rcases fork with old | current
  · simp only [writeCharge, old.rules_stateGas_none]
    have bound := sstoreCost_le_lit environment before key value
    omega
  · simp only [writeCharge, amsterdam_stateGas current, sstoreTotalA]
    have charge := sstoreChargeA_le amsterdamStateGasRules environment before key value
    have cost := sstoreCostA_le amsterdamStateGasRules environment before key value
    have size : amsterdamStateGasRules.storageSet = 97920 := rfl
    have execution : gasColdSload + amsterdamStateGasRules.storageWrite = 12100 := rfl
    rw [size] at charge
    rw [execution] at cost
    unfold sstoreSpillA
    omega

/-- The selected storage write threads its actual gas debit and credit through an exact run. -/
theorem writeStorage_forward {program : List SFunc} {environment : Sevm} {before : Devm}
    {stack : List B256} {memory : Mem} {gas : Nat} {key value : B256} {tree : SFunc} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork) (dynamic : environment.isStatic = false)
    (enough : gCallStipend < gas + writeCharge environment before key value)
    (continuation : SFunc.RunExact program environment
      (St (writeStorage environment before key value) stack memory
        (gas + writeCredit environment before key value)) tree outcome) :
    SFunc.RunExact program environment
      (St before (key :: value :: stack) memory (gas + writeCharge environment before key value))
      (.next (.reg .sstore) tree) outcome := by
  rcases fork with old | current
  · simp only [writeStorage, writeCharge, writeCredit, old.rules_stateGas_none, Nat.add_zero] at *
    exact rx_sstore old enough dynamic continuation
  · simp only [writeStorage, writeCharge, writeCredit, amsterdam_stateGas current] at *
    exact rx_sstoreS (amsterdam_stateGas current) dynamic enough continuation

/-- A write adds its charge to the prefix and carries its credit into the remaining walk. -/
theorem writeStorage_accumulated {program : List SFunc} {environment : Sevm} {before : Devm}
    {stack : List B256} {memory : Mem} {gas rest : Nat} {key value : B256} {tree : SFunc} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork) (dynamic : environment.isStatic = false)
    (enough : gCallStipend < gas + rest + writeCharge environment before key value)
    (continuation : SFunc.RunExact program environment
      (St (writeStorage environment before key value) stack memory
        ((gas + writeCredit environment before key value) + rest)) tree outcome) :
    SFunc.RunExact program environment
      (St before (key :: value :: stack) memory (gas + (writeCharge environment before key value + rest)))
      (.next (.reg .sstore) tree) outcome := by
  apply rk
  apply writeStorage_forward fork dynamic enough
  simpa only [Nat.add_assoc, Nat.add_comm rest (writeCredit environment before key value)] using continuation

/-- One forward step retains the selected storage semantics and gas credits. -/
macro "bxs" : tactic => `(tactic|
  first
  | (xunfold; apply rk; refine rx_sloadA (SupportedFork.rules_access (by assumption)) (by xroom) ?_)
  | (xunfold; apply writeStorage_accumulated (by assumption) (by assumption); rotate_left)
  | (xunfold; apply rk; refine rx_shr (h_shifts := SupportedFork.rules_shifts (by assumption)) rfl (by xroom) ?_)
  | (xunfold; apply rk; refine rx_shl (h_shifts := SupportedFork.rules_shifts (by assumption)) rfl (by xroom) ?_)
  | xs)

open Lean Elab Tactic in
/-- Advance through supported forward steps without nesting one tactic macro per instruction. -/
elab "bxrun" : tactic => do
  let mut count := 0
  while count < 100000 do
    let progressed ← (do evalTactic (← `(tactic| bxs)); pure true) <|> pure false
    if !progressed then break
    count := count + 1

end DovetailEthereum
