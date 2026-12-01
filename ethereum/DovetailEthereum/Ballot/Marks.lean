import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Packed
import DovetailEthereum.Ballot.Authorization
import Blanc.Lift.Silent

/-! The exact persistent-state effects of the three signer writes. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem read_world (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem write_world (environment : Sevm) (before : Devm) (key value : B256) :
    (writeStorage environment before key value).state =
      before.state.setStorVal environment.currentTarget key value := by
  exact DovetailEthereum.writeStorage_state _ _ _ _

/-- The concrete storage operation implementing one account's signer flag. -/
def markWorld (environment : Sevm) (state : Jaune.State) (participantSlot mask bit : B256) : Jaune.State :=
  if environment.caller.toB256 - addressSlotReadWord ((state.get environment.currentTarget).stor.get participantSlot) = 0 then
    state.setStorVal environment.currentTarget 5
      (bit ||| (~~~ mask &&& (state.get environment.currentTarget).stor.get 5))
  else state

/-- Assertions, event emission and the function return perform no persistent writes. -/
theorem after_marks_preserves_state {environment : Sevm} {before : Devm} {outcome : Outcome}
    (execution : SFunc.Run cert.prog environment before t_03fa_c17 outcome) :
    outcome.devm.state = before.state :=
  SFunc.Run.state_of_silent
    (S := [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) execution

/-- The third-account segment changes precisely its packed flag when its caller matched. -/
theorem third_mark_effect {environment : Sevm} {before : Devm} {stack : List B256}
    {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before stack memory gas) t_03d4_c16 outcome) :
    outcome.devm.state = markWorld environment before.state 3 4278190080 16777216 := by
  have run := SFunc.Run.cut execution
  unfold t_03d4_c16 at run
  winv 2 at run
  bstep run
  winv 9 at run
  rcases ric_branchTo (by simp) (show cert.prog[17]? = some t_03fa_c17 from rfl) run with
    ⟨matched, _, run⟩ | ⟨differs, _, run⟩
  · change environment.caller.toB256 - addressSlotReadWord ((before.state.get environment.currentTarget).stor.get 3) = 0 at matched
    unfold t_03e7_c16 at run
    winv 2 at run
    bstep run
    winv 6 at run
    bstep run
    have effect := after_marks_preserves_state (SFunc.RunCut.uncut run)
    simp only [St_state, write_world, read_world, readStorage_getStorVal] at effect
    simpa only [Devm.getStorVal, Devm.getAcct, markWorld, matched, ite_true,
      show Bytes.toB256 [5] = (5 : B256) from rfl,
      show Bytes.toB256 [255, 0, 0, 0] = (4278190080 : B256) from rfl,
      show Bytes.toB256 [1, 0, 0, 0] = (16777216 : B256) from rfl] using effect
  · change environment.caller.toB256 - addressSlotReadWord ((before.state.get environment.currentTarget).stor.get 3) ≠ 0 at differs
    have effect := after_marks_preserves_state (SFunc.RunCut.uncut run)
    simpa only [St_state, read_world, markWorld, differs, ite_false] using effect

/-- The second-account segment and its suffix perform exactly their conditional flag writes. -/
theorem second_mark_effect {environment : Sevm} {before : Devm} {stack : List B256}
    {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before stack memory gas) t_03b0_c15 outcome) :
    outcome.devm.state = markWorld environment (markWorld environment before.state 2 16711680 65536) 3 4278190080 16777216 := by
  have run := SFunc.Run.cut execution
  unfold t_03b0_c15 at run
  winv 2 at run
  bstep run
  winv 9 at run
  rcases ric_branchTo (by simp) (show cert.prog[16]? = some t_03d4_c16 from rfl) run with
    ⟨matched, _, run⟩ | ⟨differs, _, run⟩
  · change environment.caller.toB256 - addressSlotReadWord ((before.state.get environment.currentTarget).stor.get 2) = 0 at matched
    have own : markWorld environment before.state 2 16711680 65536 =
        before.state.setStorVal environment.currentTarget 5
          (65536 ||| (~~~(16711680 : B256) &&& (before.state.get environment.currentTarget).stor.get 5)) := by
      simp only [markWorld, matched, ite_true]
    rw [own]
    unfold t_03c3_c15 at run
    winv 2 at run
    bstep run
    winv 6 at run
    bstep run
    have effect := third_mark_effect fork (SFunc.RunCut.uncut run)
    simp only [write_world, read_world, readStorage_getStorVal] at effect
    simpa only [Devm.getStorVal, Devm.getAcct,
      show Bytes.toB256 [5] = (5 : B256) from rfl,
      show Bytes.toB256 [255, 0, 0] = (16711680 : B256) from rfl,
      show Bytes.toB256 [1, 0, 0] = (65536 : B256) from rfl] using effect
  · change environment.caller.toB256 - addressSlotReadWord ((before.state.get environment.currentTarget).stor.get 2) ≠ 0 at differs
    have own : markWorld environment before.state 2 16711680 65536 = before.state := by
      simp only [markWorld, differs, ite_false]
    rw [own]
    have effect := third_mark_effect fork (SFunc.RunCut.uncut run)
    simpa only [St_state, read_world] using effect

/-- The first-account segment and its suffix perform exactly their conditional flag writes. -/
theorem first_mark_effect {environment : Sevm} {before : Devm} {stack : List B256}
    {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before stack memory gas) t_038e_c14 outcome) :
    outcome.devm.state = markWorld environment (markWorld environment (markWorld environment before.state 1 65280 256) 2 16711680 65536) 3 4278190080 16777216 := by
  have run := SFunc.Run.cut execution
  unfold t_038e_c14 at run
  winv 2 at run
  bstep run
  winv 9 at run
  rcases ric_branchTo (by simp) (show cert.prog[15]? = some t_03b0_c15 from rfl) run with
    ⟨matched, _, run⟩ | ⟨differs, _, run⟩
  · change environment.caller.toB256 - addressSlotReadWord ((before.state.get environment.currentTarget).stor.get 1) = 0 at matched
    have own : markWorld environment before.state 1 65280 256 =
        before.state.setStorVal environment.currentTarget 5
          (256 ||| (~~~(65280 : B256) &&& (before.state.get environment.currentTarget).stor.get 5)) := by
      simp only [markWorld, matched, ite_true]
    rw [own]
    unfold t_03a1_c14 at run
    winv 2 at run
    bstep run
    winv 6 at run
    bstep run
    have effect := second_mark_effect fork (SFunc.RunCut.uncut run)
    simp only [write_world, read_world, readStorage_getStorVal] at effect
    simpa only [Devm.getStorVal, Devm.getAcct,
      show Bytes.toB256 [5] = (5 : B256) from rfl,
      show Bytes.toB256 [255, 0] = (65280 : B256) from rfl,
      show Bytes.toB256 [1, 0] = (256 : B256) from rfl] using effect
  · change environment.caller.toB256 - addressSlotReadWord ((before.state.get environment.currentTarget).stor.get 1) ≠ 0 at differs
    have own : markWorld environment before.state 1 65280 256 = before.state := by
      simp only [markWorld, differs, ite_false]
    rw [own]
    have effect := second_mark_effect fork (SFunc.RunCut.uncut run)
    simpa only [St_state, read_world] using effect

end DovetailEthereum.Ballot
