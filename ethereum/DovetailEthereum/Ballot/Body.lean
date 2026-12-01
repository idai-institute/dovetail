import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.StorageBridge

/-! Result locking and validation before the signer updates. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem load_state (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

private theorem store_state (environment : Sevm) (before : Devm) (key value : B256) :
    (writeStorage environment before key value).state =
      before.state.setStorVal environment.currentTarget key value := by
  exact DovetailEthereum.writeStorage_state _ _ _ _

/-- The cumulative world update performed by the three signer segments. -/
def markAll (environment : Sevm) (world : Jaune.State) : Jaune.State :=
  markWorld environment (markWorld environment (markWorld environment world
    1 65280 256) 2 16711680 65536) 3 4278190080 16777216

private theorem result_gate {environment : Sevm} {before : Devm} {flag : B256}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment
      (St before (flag :: stack) memory gas) t_034d_c14 outcome) :
    flag ≠ 0 ∧ outcome.devm.state = markAll environment before.state := by
  have run := SFunc.Run.cut execution
  unfold t_034d_c14 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨nonzero, _, run⟩
  · unfold t_0352_c14 at run
    winv 27 at run
    obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[37]? = some t_0278_c37 from rfl) run
    exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  · exact ⟨nonzero, first_mark_effect fork (SFunc.RunCut.uncut run)⟩

/-- Every successful result-comparison segment matches the stored root and
choice before the signer updates, and has exactly their persistent effects. -/
theorem result_agreement {environment : Sevm} {before : Devm}
    {wasFinalized oldC oldB oldA oldChoice oldRoot choice root : B256}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment
      (St before (wasFinalized :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: stack)
        memory gas) t_0335_c13 outcome) :
    root = before.getStorVal environment.currentTarget 4 ∧
    (choice &&& 255) = (before.getStorVal environment.currentTarget 5 &&& 255) ∧
    outcome.devm.state = markAll environment before.state := by
  have run := SFunc.Run.cut execution
  unfold t_0335_c13 at run
  winv 3 at run
  bstep run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[14]? = some t_034d_c14 from rfl) run with
    ⟨matched, _, run⟩ | ⟨differs, _, run⟩
  · have rootMatch := B256.eq_of_eqCheck_ne_zero (B256.eqCheck_eq_zero_iff.mp matched)
    unfold t_0341_c13 at run
    winv 2 at run
    bstep run
    winv 7 at run
    obtain ⟨choiceMatch, effect⟩ := result_gate fork (SFunc.RunCut.uncut run)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [show Bytes.toB256 [4] = (4 : B256) from rfl] using rootMatch.symm
    · simpa only [readStorage_getStorVal, show Bytes.toB256 [5] = (5 : B256) from rfl,
        show Bytes.toB256 [255] = (255 : B256) from rfl, Blanc.B256.and_comm]
        using (B256.eq_of_eqCheck_ne_zero choiceMatch).symm
    · simpa only [load_state] using effect
  · obtain ⟨impossible, _⟩ := result_gate fork (SFunc.RunCut.uncut run)
    exact (impossible (B256.eqCheck_ne_zero_iff.mp differs)).elim

/-- The first successful result locks the root and low choice byte; later calls
preserve the stored result. -/
def lockWorld (environment : Sevm) (world : Jaune.State) (root choice : B256) : Jaune.State :=
  if (world.get environment.currentTarget).stor.get 4 = 0 then
    (world.setStorVal environment.currentTarget 4 root).setStorVal environment.currentTarget 5
      ((choice &&& 255) ||| (~~~(255 : B256) &&& (world.get environment.currentTarget).stor.get 5))
  else world

set_option maxHeartbeats 400000 in
/-- The result-locking segment has exactly the conditional root and choice
writes followed by the three signer updates. -/
theorem result_lock_effect {environment : Sevm} {before : Devm}
    {wasFinalized dummy oldC oldB oldA oldChoice oldRoot choice root : B256}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment
      (St before (wasFinalized :: dummy :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: stack)
        memory gas) t_0316_c12 outcome) :
    outcome.devm.state = markAll environment (lockWorld environment before.state root choice) := by
  have run := SFunc.Run.cut execution
  unfold t_0316_c12 at run
  winv 2 at run
  bstep run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[13]? = some t_0335_c13 from rfl) run with
    ⟨empty, _, run⟩ | ⟨locked, _, run⟩
  · unfold t_0321_c12 at run
    winv 3 at run
    bstep run
    winv 2 at run
    bstep run
    winv 8 at run
    bstep run
    have effect := (result_agreement fork (SFunc.RunCut.uncut run)).2.2
    simp only [Devm.getStorVal, Devm.getAcct, store_state, load_state,
      show Bytes.toB256 [4] = (4 : B256) from rfl,
      show Bytes.toB256 [5] = (5 : B256) from rfl,
      show Bytes.toB256 [255] = (255 : B256) from rfl,
      State.setStorVal_get_self, Stor.get_set_ne _ (by decide : (4 : B256) ≠ 5)] at effect
    change (before.state.get environment.currentTarget).stor.get 4 = 0 at empty
    simpa only [lockWorld, empty, ite_true, Blanc.B256.and_comm] using effect
  · have effect := (result_agreement fork (SFunc.RunCut.uncut run)).2.2
    change (before.state.get environment.currentTarget).stor.get 4 ≠ 0 at locked
    simpa only [lockWorld, locked, ite_false, load_state] using effect

/-- A proposed result is compatible with an unlocked or equal stored result. -/
def ResultCompatible (environment : Sevm) (world : Jaune.State) (root choice : B256) : Prop :=
  (world.get environment.currentTarget).stor.get 4 = 0 ∨
    ((world.get environment.currentTarget).stor.get 4 = root ∧
      ((world.get environment.currentTarget).stor.get 5 &&& 255) = (choice &&& 255))

/-- A successful result-locking segment rejects a root or choice conflict with
an already locked result. -/
theorem result_lock_compatible {environment : Sevm} {before : Devm}
    {wasFinalized dummy oldC oldB oldA oldChoice oldRoot choice root : B256}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment
      (St before (wasFinalized :: dummy :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: stack)
        memory gas) t_0316_c12 outcome) :
    ResultCompatible environment before.state root choice := by
  have run := SFunc.Run.cut execution
  unfold t_0316_c12 at run
  winv 2 at run
  bstep run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[13]? = some t_0335_c13 from rfl) run with
    ⟨empty, _, _⟩ | ⟨_, _, run⟩
  · exact Or.inl empty
  · obtain ⟨rootMatch, choiceMatch, _⟩ := result_agreement fork (SFunc.RunCut.uncut run)
    refine Or.inr ⟨?_, ?_⟩
    · simpa only [Devm.getStorVal, Devm.getAcct, load_state] using rootMatch.symm
    · simpa only [Devm.getStorVal, Devm.getAcct, load_state] using choiceMatch.symm

/-- The result checks and exact persistent-state effects of the attestation body. -/
def BodyResult (environment : Sevm) (world : Jaune.State) (root choice : B256) (outcome : Outcome) : Prop :=
  ResultCompatible environment world root choice ∧
    outcome.devm.state = markAll environment (lockWorld environment world root choice)

/-- Successful result locking has both the required conflict check and the
specified root, choice and signer effects. -/
theorem result_lock_result {environment : Sevm} {before : Devm}
    {wasFinalized dummy oldC oldB oldA oldChoice oldRoot choice root : B256}
    {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment
      (St before (wasFinalized :: dummy :: oldC :: oldB :: oldA :: oldChoice :: oldRoot :: choice :: root :: stack)
        memory gas) t_0316_c12 outcome) :
    BodyResult environment before.state root choice outcome :=
  ⟨result_lock_compatible fork execution, result_lock_effect fork execution⟩

end DovetailEthereum.Ballot
