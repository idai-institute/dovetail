import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Prefix
import DovetailEthereum.Ballot.ResultGuard

/-! Composition of authorization, result guards and persistent-state effects. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem load_state (environment : Sevm) (before : Devm) (key : B256) :
    (readStorage environment before key).state = before.state := by
  exact DovetailEthereum.readStorage_state _ _ _

/-- The complete successful internal-call summary, stated over the initial world. -/
def InternalResult (environment : Sevm) (world : Jaune.State)
    (root choice : B256) (outcome : Outcome) : Prop :=
  root ≠ 0 ∧
    B256.ltCheck (choice &&& 255)
      ((((world.get environment.currentTarget).stor.get 3) / (2 ^ 160 : Nat).toB256) &&& 255) ≠ 0 ∧
    BodyResult environment world root choice outcome

private theorem validation_tail {environment : Sevm} {before : Devm}
    {flag choice root : B256} {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before (flag :: choice :: root :: stack) memory gas)
      t_029f_c10 outcome) : BodyResult environment before.state root choice outcome := by
  have run := SFunc.Run.cut execution
  unfold t_029f_c10 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_02a4_c10 at run
    winv 27 at run
    obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[36]? = some t_0278_c36 from rfl) run
    exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  · exact snapshot_effect fork (SFunc.RunCut.uncut run)

/-- Successful result validation has the input checks and the complete body effect. -/
theorem validation_result {environment : Sevm} {before : Devm}
    {choice root : B256} {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before (choice :: root :: stack) memory gas)
      t_0281_c9 outcome) : InternalResult environment before.state root choice outcome := by
  obtain ⟨nonzero, inRange⟩ := attest_result_validated fork execution
  refine ⟨nonzero, inRange, ?_⟩
  have run := SFunc.Run.cut execution
  unfold t_0281_c9 at run
  winv 7 at run
  rcases ric_branchTo (by simp) (show cert.prog[10]? = some t_029f_c10 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_028b_c9 at run
    winv 2 at run
    bstep run
    winv 13 at run
    have effect := validation_tail fork (SFunc.RunCut.uncut run)
    simpa only [load_state] using effect
  · exact validation_tail fork (SFunc.RunCut.uncut run)

private theorem authorization_guard {environment : Sevm} {before : Devm}
    {flag choice root : B256} {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before (flag :: choice :: root :: stack) memory gas)
      t_023c_c9 outcome) : InternalResult environment before.state root choice outcome := by
  have run := SFunc.Run.cut execution
  unfold t_023c_c9 at run
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  · exact validation_result fork (SFunc.RunCut.uncut run)

private theorem authorization_tail {environment : Sevm} {before : Devm}
    {flag choice root : B256} {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before (flag :: choice :: root :: stack) memory gas)
      t_0227_c8 outcome) : InternalResult environment before.state root choice outcome := by
  have run := SFunc.Run.cut execution
  unfold t_0227_c8 at run
  winv 3 at run
  rcases ric_branchTo (by simp) (show cert.prog[9]? = some t_023c_c9 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_022d_c8 at run
    winv 2 at run
    bstep run
    winv 8 at run
    have result := authorization_guard fork (SFunc.RunCut.uncut run)
    simpa only [load_state] using result
  · exact authorization_guard fork (SFunc.RunCut.uncut run)

/-- Successful internal attest execution validates its result and performs exactly
the result-locking and signer updates, measured against the original world. -/
theorem attest_internal_result {environment : Sevm} {before : Devm}
    {choice root : B256} {stack : List B256} {memory : Mem} {gas : Nat} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (execution : SFunc.Run cert.prog environment (St before (choice :: root :: stack) memory gas)
      t_0204_c35 outcome) : InternalResult environment before.state root choice outcome := by
  have run := SFunc.Run.cut execution
  unfold t_0204_c35 at run
  winv 2 at run
  bstep run
  winv 10 at run
  rcases ric_branchTo (by simp) (show cert.prog[8]? = some t_0227_c8 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  · unfold t_0218_c35 at run
    winv 2 at run
    bstep run
    winv 8 at run
    have result := authorization_tail fork (SFunc.RunCut.uncut run)
    simpa only [load_state] using result
  · have result := authorization_tail fork (SFunc.RunCut.uncut run)
    simpa only [load_state] using result

end DovetailEthereum.Ballot
