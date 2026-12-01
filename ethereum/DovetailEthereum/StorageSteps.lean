import DovetailEthereum.Forks
import Blanc.Lift.AmsterdamWalk
import Blanc.Lift.InvWalkStep

/-! Storage successors and inverse walks retain the actual fork's meter and access records. -/

namespace DovetailEthereum

open Jaune Blanc Blanc.Lift

/-- A storage read retains Amsterdam's block access-list observations. -/
abbrev readStorage := afterSloadA

/-- A storage write uses the selected execution and state-gas semantics. -/
def writeStorage (environment : Sevm) (before : Devm) (key value : B256) : Devm :=
  match environment.benvStat.rules.stateGas with
  | none => afterSstore environment before key value
  | some state => afterSstoreA state environment before key value

/-- Reading storage does not change persistent state. -/
theorem readStorage_state (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state :=
  afterSloadA_state environment before key

/-- Writing storage changes exactly the addressed slot. -/
theorem writeStorage_state (environment : Sevm) (before : Devm) (key value : B256) :
    (writeStorage environment before key value).state =
      before.state.setStorVal environment.currentTarget key value := by
  unfold writeStorage
  split
  · unfold afterSstore; split <;> rfl
  · unfold afterSstoreA; split <;> rfl

/-- Reading storage leaves every slot's value unchanged. -/
theorem readStorage_getStorVal (environment : Sevm) (before : Devm) (key : B256)
    (address : Adr) (slot : B256) :
    (readStorage environment before key).getStorVal address slot = before.getStorVal address slot :=
  afterSloadA_getStorVal environment before key address slot

/-- A read preserves the current contract's storage values. -/
theorem getStorVal_readStorage (environment : Sevm) (before : Devm) (key slot : B256) :
    (readStorage environment before key).getStorVal environment.currentTarget slot =
      before.getStorVal environment.currentTarget slot :=
  readStorage_getStorVal environment before key environment.currentTarget slot

/-- Reading storage leaves the account's complete storage unchanged. -/
theorem readStorage_getStor (environment : Sevm) (before : Devm) (key : B256) (address : Adr) :
    (readStorage environment before key).getStor address = before.getStor address := by
  change ((readStorage environment before key).state.get address).stor = _
  rw [readStorage_state]
  rfl

/-- A write changes exactly one slot in the current account's complete storage. -/
theorem writeStorage_getStor_self (environment : Sevm) (before : Devm) (key value : B256) :
    (writeStorage environment before key value).getStor environment.currentTarget =
      (before.getStor environment.currentTarget).set key value := by
  change ((writeStorage environment before key value).state.get environment.currentTarget).stor = _
  rw [writeStorage_state, State.setStorVal_get_self]
  rfl

/-- Storage reads do not emit logs. -/
theorem readStorage_logs (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).logs = before.logs := by
  exact afterSloadA_logs environment before key

/-- Storage writes do not emit logs. -/
theorem writeStorage_logs (environment : Sevm) (before : Devm) (key value : B256) :
    (writeStorage environment before key value).logs = before.logs := by
  unfold writeStorage
  split
  · unfold afterSstore; split <;> rfl
  · unfold afterSstoreA Devm.balReadAccount Devm.balReadStorage
    dsimp only
    split <;> split <;> rfl

/-- Successful storage writes have the selected fork's successor, including its state-gas meter. -/
theorem writeStorage_inv {environment : Sevm} {before after : Devm} {stack : List B256}
    {memory : Mem} {gas : Nat} {key value : B256}
    (fork : SupportedFork environment.benvStat.fork)
    (run : Ninst.Run environment (St before (key :: value :: stack) memory gas) (.reg .sstore) after) :
    ∃ gas', after = St (writeStorage environment before key value) stack memory gas' := by
  rcases fork with old | current
  · simpa only [writeStorage, old.rules_stateGas_none] using ri_sstore old run
  · simpa only [writeStorage, amsterdam_stateGas current] using
      ri_sstoreA (amsterdam_stateGas current) run

/-- A straight-line step selects the actual storage successor; all other effects are unchanged. -/
def ballotStep (environment : Sevm) : Ninst → Devm → List B256 → Mem → Option (Devm × List B256 × Mem)
  | .reg .sload, before, key :: stack, memory =>
      some (readStorage environment before key, before.getStorVal environment.currentTarget key :: stack, memory)
  | .reg .sstore, before, key :: value :: stack, memory =>
      some (writeStorage environment before key value, stack, memory)
  | instruction, before, stack, memory => stepX environment instruction before stack memory

/-- Inverting a supported instruction preserves the complete actual successor outside remaining gas. -/
theorem ballotStep_inv {environment : Sevm} {before base after : Devm}
    {stack nextStack : List B256} {memory nextMemory : Mem} {gas : Nat} {instruction : Ninst}
    (fork : SupportedFork environment.benvStat.fork)
    (run : Ninst.Run environment (St before stack memory gas) instruction after)
    (step : ballotStep environment instruction before stack memory = some (base, nextStack, nextMemory)) :
    ∃ gas', after = St base nextStack nextMemory gas' := by
  by_cases read : instruction = .reg .sload
  · subst instruction
    rcases stack with _ | ⟨key, stack⟩
    · simp [ballotStep, stepX] at step
    · simp only [ballotStep, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl⟩ := step
      exact ri_sloadA fork.rules_access run
  by_cases write : instruction = .reg .sstore
  · subst instruction
    rcases stack with _ | ⟨key, _ | ⟨value, stack⟩⟩
    · simp [ballotStep, stepX] at step
    · simp [ballotStep, stepX] at step
    · simp only [ballotStep, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl⟩ := step
      exact writeStorage_inv fork run
  · have same : ballotStep environment instruction before stack memory =
        stepX environment instruction before stack memory := by
      unfold ballotStep
      split
      · exact absurd rfl read
      · exact absurd rfl write
      · rfl
    exact ri_stepX_nonstorage read write run (same.symm.trans step)

/-- Invert one certified step using the ballot's explicit fork scope. -/
macro "bstep " h:ident : tactic => `(tactic|
  first
  | (have h' := ric_dest $h; clear $h; obtain ⟨_, $h:ident⟩ := h')
  | (have h' := ric_next $h; clear $h; obtain ⟨_, hd, $h:ident⟩ := h'
     obtain ⟨_, e⟩ := ballotStep_inv ‹SupportedFork _› hd rfl
     try dsimp only [List.set, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at e
     subst e; clear hd))

end DovetailEthereum
