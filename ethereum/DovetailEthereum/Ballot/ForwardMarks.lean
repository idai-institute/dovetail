import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Marks
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of each conditional signer write. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

/-- Entry tree for each of the three conditional signer writes. -/
def signerEntry (participant : Fin 3) : SFunc :=
  match participant.val with
  | 0 => t_038e_c14
  | 1 => t_03b0_c15
  | _ => t_03d4_c16

/-- The continuation immediately after a conditional signer write. -/
def signerNext (participant : Fin 3) : SFunc :=
  match participant.val with
  | 0 => t_03b0_c15
  | 1 => t_03d4_c16
  | _ => t_03fa_c17

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem store_world (environment : Sevm) (before : Devm) (key value : B256) :
    (writeStorage environment before key value).state =
      before.state.setStorVal environment.currentTarget key value := by
  exact DovetailEthereum.writeStorage_state _ _ _ _

private theorem solc_mask (word : B256) :
    (Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]) &&& word =
      addressSlotReadWord word := rfl

/-- Each signer segment executes its exact conditional write within a fixed gas bound. -/
theorem signer_forward (participant : Fin 3) (environment : Sevm) (before : Devm) (memory : Mem)
    (stack : List B256) (room : stack.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork) (dynamic : environment.isStatic = false) :
    ∃ charge, charge ≤ 115000 ∧ ∃ credit after,
      after.state = markWorld environment before.state (participant.val + 1).toB256
        (255 * 256 ^ (participant.val + 1)).toB256 (256 ^ (participant.val + 1)).toB256 ∧
      after.logs = before.logs ∧ ∀ gas, 2301 ≤ gas → ∀ outcome,
      SFunc.RunExact cert.prog environment (St after stack memory (gas + credit))
        (signerNext participant) outcome →
      SFunc.RunExact cert.prog environment (St before stack memory (gas + charge))
        (signerEntry participant) outcome := by
  by_cases matched : environment.caller.toB256 -
      addressSlotReadWord (before.getStorVal environment.currentTarget (participant.val + 1).toB256) = 0
  all_goals fin_cases participant
  all_goals
    dsimp only [Nat.add] at matched
    simp only [show (1 : Nat).toB256 = (1 : B256) from rfl,
      show (2 : Nat).toB256 = (2 : B256) from rfl,
      show (3 : Nat).toB256 = (3 : B256) from rfl] at matched
  all_goals
    refine ⟨_, ?_, _, _, ?_, ?_, by
      intro gas enough outcome continuation
      repeat
        first
        | xcontinue continuation
        | bxs
        | simp only [solc_mask, getStorVal_readStorage]
        | simp only [show Bytes.toB256 [1] = (1 : B256) from rfl,
          show Bytes.toB256 [2] = (2 : B256) from rfl,
          show Bytes.toB256 [3] = (3 : B256) from rfl]
      all_goals try simp only [gCallStipend]
      all_goals omega⟩
  all_goals try (solve | xcost [fun b k v => writeCharge_le environment b k v fork])
  all_goals try (solve | simp only [readStorage_logs, writeStorage_logs])
  all_goals
    simp only [markWorld, Devm.getStorVal, Devm.getAcct] at matched ⊢
    simp only [load_world, store_world,
      show Bytes.toB256 [5] = (5 : B256) from rfl,
      show (1 : Nat).toB256 = (1 : B256) from rfl,
      show (2 : Nat).toB256 = (2 : B256) from rfl,
      show (3 : Nat).toB256 = (3 : B256) from rfl,
      matched, ite_true, ite_false]
  all_goals rfl

end DovetailEthereum.Ballot
