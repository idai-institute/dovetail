import DovetailEthereum.StorageForward
import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.GetterWords
import Blanc.Lift.WalkCost
import Blanc.Lift.CreationOps

/-! Gas-exact construction of both event-emission paths. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

private theorem readStorage_state (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

/-- The event topics and data of an accepted attestation. -/
def attestedLog (environment : Sevm) (root choice : B256) : Log :=
  ⟨environment.currentTarget,
    [0x430dddc259e95f54ee20a26722cb44012af5efe3765ddea2edb3675c0e23cd91,
      environment.caller.toB256, root], choice.toBytes⟩

/-- The event topics and data of the first unanimous finalization. -/
def finalizedLog (environment : Sevm) (root choice : B256) : Log :=
  ⟨environment.currentTarget,
    [0x229a74f8f240839ae623fe7162e0d104069125357819563bcc91b95fe57c9e5a, root], choice.toBytes⟩

private theorem rx_log2_word {fs : List SFunc} {environment : Sevm} {before : Devm}
    {stack : List B256} {memory original : Mem} {gas : Nat} {next : SFunc} {outcome : Outcome}
    {value offset size topic root : B256} {n : Nat}
    (dynamic : environment.isStatic = false)
    (image : memory = original.write 128 value.toBytes)
    (originalLayout : FpM 128 n original) (layout : FpM 128 160 memory)
    (offsetMatches : offset.toNat = 128) (length : size.toNat = 32)
    (continuation : SFunc.RunExact fs environment
      (St (before.addLog ⟨environment.currentTarget, [topic, root], value.toBytes⟩)
        stack memory gas) next outcome) :
    SFunc.RunExact fs environment
      (St before (offset :: size :: topic :: root :: stack) memory (gas + 1381))
      (.next (.reg (.log 2)) next) outcome := by
  subst image
  refine rx_log2 (c := 1381) dynamic ?_ ?_ ?_ continuation
  · rw [offsetMatches, length, layout.extCost (by omega)]
    decide +kernel
  · rw [offsetMatches, length]
    exact originalLayout.readback 128 value
  · rw [offsetMatches, length]
    exact layout.read_self (by omega)

/-- Event emission has a bounded successful run and appends exactly the expected logs. -/
theorem events_forward (environment : Sevm) (before : Devm) (memory : Mem)
    (oldFinalized finalized : Bool) (oldC oldB oldA oldChoice oldRoot choice root tag : B256)
    (tail : List B256) (room : tail.length ≤ 980)
    (fork : SupportedFork environment.benvStat.fork) (dynamic : environment.isStatic = false)
    (layout : FpM 128 96 memory)
    (storedRoot : before.getStorVal environment.currentTarget 4 = root)
    (storedChoice : before.getStorVal environment.currentTarget 5 &&& 255 = choice)
    (canonical : choice &&& 255 = choice) :
    ∃ charge, charge ≤ 10000 ∧ ∃ after outputMemory,
      after.state = before.state ∧
      after.logs = before.logs ++ [attestedLog environment root choice] ++
        (if finalized && !oldFinalized then [finalizedLog environment root choice] else []) ∧
      ∀ gas, SFunc.RunExact cert.prog environment
        (St before (abiBool finalized :: abiBool oldFinalized :: oldC :: oldB :: oldA ::
          oldChoice :: oldRoot :: choice :: root :: tag :: tail) memory (gas + charge))
        t_0583_c28 (.returned (St after tail outputMemory gas)) := by
  cases oldFinalized <;> cases finalized
  all_goals
    refine ⟨_, ?_, _, _, ?_, ?_, by
      intro gas
      bxrun
      all_goals simp only [show Bytes.toB256 [255] = (255 : B256) from rfl, canonical]
      all_goals try
        apply rk
        refine rx_log2_word dynamic rfl (by xfp) (by xfp) (by decide) (by decide) ?_
        bxrun⟩
  all_goals first
    | xcost []
    | (simp only [readStorage_state, Devm.addLog_state])
    | (simp [readStorage_logs, Devm.addLog_logs, attestedLog, finalizedLog,
        List.append_assoc, show Bytes.toB256 [255] = (255 : B256) from rfl,
        show Bytes.toB256 [4] = (4 : B256) from rfl,
        show Bytes.toB256 [5] = (5 : B256) from rfl,
        readStorage_getStorVal, Devm.addLog_getStorVal,
        canonical, storedRoot, storedChoice]
       all_goals decide +kernel)

end DovetailEthereum.Ballot
