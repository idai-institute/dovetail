import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Body
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the conditional result writes. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem store_world (environment : Sevm) (before : Devm) (key value : B256) :
    (writeStorage environment before key value).state =
      before.state.setStorVal environment.currentTarget key value := by
  exact DovetailEthereum.writeStorage_state _ _ _ _

/-- Result locking executes both writes exactly when the old root is zero. -/
theorem lock_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (wasFinalized dummy oldC oldB oldA oldChoice oldRoot choice root : B256)
    (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork) (dynamic : environment.isStatic = false) :
    ∃ charge, charge ≤ 225000 ∧ ∃ credit after,
      after.state = lockWorld environment before.state root choice ∧ after.logs = before.logs ∧
      ∀ gas, 2301 ≤ gas → ∀ outcome,
      SFunc.RunExact cert.prog environment (St after
        (wasFinalized :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + credit)) t_0335_c13 outcome →
      SFunc.RunExact cert.prog environment (St before
        (wasFinalized :: dummy :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + charge)) t_0316_c12 outcome := by
  by_cases empty : before.getStorVal environment.currentTarget 4 = 0
  all_goals
    refine ⟨_, ?_, _, _, ?_, ?_, by
      intro gas enough outcome continuation
      repeat
        first
        | xcontinue continuation
        | bxs
        | simp only [show Bytes.toB256 [4] = (4 : B256) from rfl, empty]
      all_goals try simp only [gCallStipend]
      all_goals omega⟩
  all_goals first
    | xcost [fun b k v => writeCharge_le environment b k v fork]
    | simp only [readStorage_logs, writeStorage_logs]
    | (simp only [lockWorld, Devm.getStorVal, Devm.getAcct] at empty ⊢
       simp only [store_world, load_world,
         show Bytes.toB256 [4] = (4 : B256) from rfl,
         show Bytes.toB256 [5] = (5 : B256) from rfl,
         show Bytes.toB256 [255] = (255 : B256) from rfl,
         State.setStorVal_get_self, Stor.get_set_ne _ (by decide : (4 : B256) ≠ 5),
         empty, ite_true, ite_false])

end DovetailEthereum.Ballot
