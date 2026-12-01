import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardDecoder
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the three post-write signer assertions. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

/-- Entry tree for the post-write assertion of each signer flag. -/
def signerAssertionEntry (participant : Fin 3) : SFunc :=
  match participant.val with
  | 0 => t_04ca_c24
  | 1 => t_04fe_c25
  | _ => t_0533_c26

/-- Continuation after each post-write signer assertion. -/
def signerAssertionNext (participant : Fin 3) : SFunc :=
  match participant.val with
  | 0 => t_04fe_c25
  | 1 => t_0533_c26
  | _ => t_0569_c27

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem solc_mask (word : B256) :
    (Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]) &&& word =
      addressSlotReadWord word := rfl

/-- A flag equal to its old value or the matching caller passes its concrete assertion. -/
theorem signer_assertion_forward (participant : Fin 3)
    (environment : Sevm) (before : Devm) (memory : Mem)
    (oldFlags : Fin 3 → Bool) (current : Bool)
    (finalized wasFinalized oldChoice oldRoot choice root : B256)
    (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork)
    (readFlag : before.getStorVal environment.currentTarget 5 /
      (256 ^ (participant.val + 1)).toB256 &&& 255 = abiBool current)
    (expected : current = (oldFlags participant || decide (environment.caller.toB256 =
      addressSlotReadWord (before.getStorVal environment.currentTarget (participant.val + 1).toB256)))) :
    ∃ charge, charge ≤ 5000 ∧ ∃ after,
      after.state = before.state ∧ after.logs = before.logs ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment (St after
        (finalized :: wasFinalized :: abiBool (oldFlags 2) :: abiBool (oldFlags 1) ::
          abiBool (oldFlags 0) :: oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + 0)) (signerAssertionNext participant) outcome →
      SFunc.RunExact cert.prog environment (St before
        (finalized :: wasFinalized :: abiBool (oldFlags 2) :: abiBool (oldFlags 1) ::
          abiBool (oldFlags 0) :: oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + charge)) (signerAssertionEntry participant) outcome := by
  have expectedWord : (if oldFlags participant then (1 : B256) else
      B256.eqCheck environment.caller.toB256
        (addressSlotReadWord (before.getStorVal environment.currentTarget (participant.val + 1).toB256))) =
      abiBool current := by
    cases previous : oldFlags participant <;> simp [expected, previous, abiBool, B256.eqCheck]
  cases previous : oldFlags participant <;> cases current
  all_goals simp only [previous, Bool.false_or, Bool.true_or] at expected
  all_goals try contradiction
  all_goals fin_cases participant
  all_goals
    first
    | change oldFlags 0 = _ at previous
    | change oldFlags 1 = _ at previous
    | change oldFlags 2 = _ at previous
    dsimp only [Nat.add] at expectedWord readFlag
    first
    | change (if oldFlags 0 then (1 : B256) else B256.eqCheck environment.caller.toB256
        (addressSlotReadWord (before.getStorVal environment.currentTarget 1))) = _ at expectedWord
    | change (if oldFlags 1 then (1 : B256) else B256.eqCheck environment.caller.toB256
        (addressSlotReadWord (before.getStorVal environment.currentTarget 2))) = _ at expectedWord
    | change (if oldFlags 2 then (1 : B256) else B256.eqCheck environment.caller.toB256
        (addressSlotReadWord (before.getStorVal environment.currentTarget 3))) = _ at expectedWord
    simp only [previous, Bool.false_eq_true, ite_true, ite_false] at expectedWord
    simp only [show (256 ^ 1 : Nat).toB256 = (256 : B256) from rfl,
      show (256 ^ 2 : Nat).toB256 = (65536 : B256) from rfl,
      show (256 ^ 3 : Nat).toB256 = (16777216 : B256) from rfl] at readFlag
    refine ⟨_, ?_, _, ?_, ?_, by
      intro gas outcome continuation
      simp only [previous] at continuation ⊢
      repeat
        first
        | xcontinue continuation
        | bxs
        | simp only [solc_mask, getStorVal_readStorage]
        | simp only [show Bytes.toB256 [1] = (1 : B256) from rfl,
          show Bytes.toB256 [2] = (2 : B256) from rfl,
          show Bytes.toB256 [3] = (3 : B256) from rfl,
          show Bytes.toB256 [5] = (5 : B256) from rfl,
          show Bytes.toB256 [255] = (255 : B256) from rfl,
          show Bytes.toB256 [1, 0] = (256 : B256) from rfl,
          show Bytes.toB256 [1, 0, 0] = (65536 : B256) from rfl,
          show Bytes.toB256 [1, 0, 0, 0] = (16777216 : B256) from rfl,
          readFlag, expectedWord]⟩
  all_goals first | xcost [] | simp [load_world, readStorage_logs]

end DovetailEthereum.Ballot
