import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.ForwardDecoder
import DovetailEthereum.Ballot.ForwardSupport

/-! Bounded forward execution of the root, choice and finalization preservation assertions. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

set_option maxRecDepth 4096

private theorem load_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem left_byte_mask (word : B256) : (255 : B256) &&& word = word &&& 255 :=
  Blanc.B256.and_comm _ _

/-- Preserved root, choice and finalization pass the actual post-write assertions. -/
theorem preservation_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (oldFinalized finalized : Bool) (oldC oldB oldA oldChoice oldRoot choice root : B256)
    (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork)
    (readRoot : before.getStorVal environment.currentTarget 4 = root)
    (readChoice : before.getStorVal environment.currentTarget 5 &&& 255 = choice &&& 255)
    (rootPreserved : oldRoot = 0 ∨ oldRoot = root)
    (choicePreserved : oldRoot = 0 ∨ oldChoice &&& 255 = choice &&& 255)
    (monotone : oldFinalized = true → finalized = true) :
    ∃ charge, charge ≤ 5000 ∧ ∃ after,
      after.state = before.state ∧ after.logs = before.logs ∧ ∀ gas outcome,
      SFunc.RunExact cert.prog environment (St after
        (abiBool finalized :: abiBool oldFinalized :: oldC :: oldB :: oldA ::
          oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + 0)) t_04ca_c24 outcome →
      SFunc.RunExact cert.prog environment (St before
        (abiBool finalized :: abiBool oldFinalized :: oldC :: oldB :: oldA ::
          oldChoice :: oldRoot :: choice :: root :: tail)
        memory (gas + charge)) t_047a_c21 outcome := by
  cases oldFinalized <;> cases finalized
  all_goals try (have impossible := monotone rfl; cases impossible)
  all_goals by_cases empty : oldRoot = 0
  all_goals
    have rootComparison : B256.eqCheck (before.getStorVal environment.currentTarget 4) oldRoot = 1 ∨ oldRoot = 0 := by
      rcases rootPreserved with zero | same
      · exact Or.inr zero
      · exact Or.inl (by simp [readRoot, same, B256.eqCheck])
    have choiceComparison : B256.eqCheck (before.getStorVal environment.currentTarget 5 &&& 255)
        (oldChoice &&& 255) = 1 ∨ oldRoot = 0 := by
      rcases choicePreserved with zero | same
      · exact Or.inr zero
      · exact Or.inl (by simp [readChoice, same, B256.eqCheck])
    first
    | subst oldRoot
      refine ⟨_, ?_, _, ?_, ?_, by
        intro gas outcome continuation
        repeat first | xcontinue continuation | bxs⟩
    | have rootFlag := B256.eqCheck_eq_zero_iff.mpr empty
      have rootEqual := rootComparison.resolve_right empty
      have choiceEqual := choiceComparison.resolve_right empty
      refine ⟨_, ?_, _, ?_, ?_, by
        intro gas outcome continuation
        repeat
          first
          | xcontinue continuation
          | bxs
          | simp only [getStorVal_readStorage,
            show Bytes.toB256 [4] = (4 : B256) from rfl,
            show Bytes.toB256 [5] = (5 : B256) from rfl,
            show Bytes.toB256 [255] = (255 : B256) from rfl,
            left_byte_mask, rootEqual, choiceEqual]⟩
  all_goals first | xcost [] | simp [load_world, readStorage_logs]

end DovetailEthereum.Ballot
