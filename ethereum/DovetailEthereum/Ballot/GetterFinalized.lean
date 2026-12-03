import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.GetterReturns
import DovetailEthereum.Ballot.GetterWords

/-! The short-circuit finalized getter returns the exact conjunction of the model flags. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

private theorem boolean_zero_test (flag : Bool) :
    B256.eqCheck (abiBool flag) 0 = 0 ↔ flag = true := by
  cases flag <;> decide +kernel

private theorem boolean_nonzero_test (flag : Bool) :
    B256.eqCheck (abiBool flag) 0 ≠ 0 ↔ flag = false := by
  cases flag <;> decide +kernel

private theorem finalized_tail {environment : Sevm} {before : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} {value dummy tag : B256} {outcome : Outcome}
    (execution : SFunc.Run cert.prog environment
      (St before (value :: dummy :: tag :: tail) memory gas) t_01ff_c7 outcome) :
    ∃ gas', outcome = .returned (St before (value :: tail) memory gas') := by
  have run := SFunc.Run.cut execution
  unfold t_01ff_c7 at run
  winv 4 at run
  obtain ⟨_, same⟩ := ric_ret run
  exact ⟨_, Seg.done.inj same⟩

private theorem finalized_last (state : Dovetail.Ethereum.Ballot.State) (flag : Bool)
    {environment : Sevm} {before : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} {dummy tag : B256} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (read : before.getStorVal environment.currentTarget 5 =
      (Dovetail.Ethereum.Ballot.packedResult state).toB256)
    (execution : SFunc.Run cert.prog environment
      (St before (abiBool flag :: dummy :: tag :: tail) memory gas) t_01ea_c6 outcome) :
    ∃ middle gas', outcome = .returned
      (St middle (abiBool (flag && state.signed 2) :: tail) memory gas') := by
  have run := SFunc.Run.cut execution
  unfold t_01ea_c6 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[7]? = some t_01ff_c7 from rfl) run with
    ⟨zero, _, run⟩ | ⟨nonzero, _, run⟩
  · have truth := (boolean_zero_test flag).mp zero
    subst flag
    unfold t_01f1_c6 at run
    winv 2 at run
    bstep run
    winv 5 at run
    have last : Bytes.toB256 [255] &&& (before.getStorVal environment.currentTarget (Bytes.toB256 [5]) /
        Bytes.toB256 [1, 0, 0, 0]) = abiBool (state.signed 2) := by
      rw [Blanc.B256.and_comm]
      change before.getStorVal environment.currentTarget 5 / 16777216 &&& 255 = _
      rw [read]
      exact packed_signer_value state 2
    rw [last] at run
    obtain ⟨_, same⟩ := finalized_tail (SFunc.RunCut.uncut run)
    exact ⟨_, _, same⟩
  · have falsehood := (boolean_nonzero_test flag).mp nonzero
    subst flag
    obtain ⟨_, same⟩ := finalized_tail (SFunc.RunCut.uncut run)
    exact ⟨_, _, same⟩

/-- The internal finalized computation returns the canonical conjunction and preserves memory. -/
theorem finalized_internal (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} {tag : B256} {outcome : Outcome}
    (fork : SupportedFork environment.benvStat.fork)
    (read : before.getStorVal environment.currentTarget 5 =
      (Dovetail.Ethereum.Ballot.packedResult state).toB256)
    (execution : SFunc.Run cert.prog environment
      (St before (tag :: tail) memory gas) t_01c8_c32 outcome) :
    ∃ middle gas', outcome = .returned
      (St middle (abiBool ((state.signed 0 && state.signed 1) && state.signed 2) :: tail) memory gas') := by
  have run := SFunc.Run.cut execution
  unfold t_01c8_c32 at run
  winv 2 at run
  bstep run
  winv 10 at run
  have first : Bytes.toB256 [255] &&& (before.getStorVal environment.currentTarget (Bytes.toB256 [5]) /
      Bytes.toB256 [1, 0]) = abiBool (state.signed 0) := by
    rw [Blanc.B256.and_comm]
    change before.getStorVal environment.currentTarget 5 / 256 &&& 255 = _
    rw [read]
    exact packed_signer_value state 0
  rw [first] at run
  rcases ric_branchTo (by simp) (show cert.prog[6]? = some t_01ea_c6 from rfl) run with
    ⟨zero, _, run⟩ | ⟨nonzero, _, run⟩
  · have truth := (boolean_zero_test (state.signed 0)).mp zero
    unfold t_01dd_c32 at run
    winv 2 at run
    bstep run
    winv 5 at run
    have second : Bytes.toB256 [255] &&& ((readStorage environment before (Bytes.toB256 [5])).getStorVal
        environment.currentTarget (Bytes.toB256 [5]) / Bytes.toB256 [1, 0, 0]) = abiBool (state.signed 1) := by
      rw [Blanc.B256.and_comm, getStorVal_readStorage]
      change before.getStorVal environment.currentTarget 5 / 65536 &&& 255 = _
      rw [read]
      exact packed_signer_value state 1
    rw [second] at run
    have read' : (readStorage environment (readStorage environment before (Bytes.toB256 [5]))
        (Bytes.toB256 [5])).getStorVal environment.currentTarget 5 =
        (Dovetail.Ethereum.Ballot.packedResult state).toB256 := by
      rw [getStorVal_readStorage, getStorVal_readStorage, read]
    have result := finalized_last state (state.signed 1) fork read' (SFunc.RunCut.uncut run)
    simpa only [truth, Bool.true_and] using result
  · have falsehood := (boolean_nonzero_test (state.signed 0)).mp nonzero
    have read' : (readStorage environment before (Bytes.toB256 [5])).getStorVal
        environment.currentTarget 5 = (Dovetail.Ethereum.Ballot.packedResult state).toB256 := by
      rw [getStorVal_readStorage, read]
    have result := finalized_last state (state.signed 0) fork read' (SFunc.RunCut.uncut run)
    simpa only [falsehood, Bool.false_and] using result

/-- The three short-circuit Boolean flags are equivalent to model finalization. -/
theorem finalized_bool (state : Dovetail.Ethereum.Ballot.State) :
    decide state.Finalized = ((state.signed 0 && state.signed 1) && state.signed 2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · intro finalized
    exact ⟨⟨finalized 0, finalized 1⟩, finalized 2⟩
  · rintro ⟨⟨first, second⟩, third⟩ index
    fin_cases index
    · exact first
    · exact second
    · exact third

/-- The executed finalized getter returns exactly the model finalization Boolean. -/
theorem finalized_getter (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    {environment : Sevm} {before after : Devm} {memory : Mem} {gas : Nat} {tail : List B256}
    (fork : SupportedFork environment.benvStat.fork)
    (represented : Represents config state environment before)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment (St before tail memory gas) t_0173_c39 (.halted after)) :
    after.output = (abiBool (decide state.Finalized)).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_0173_c39 at run
  winv 3 at run
  obtain ⟨_, returned | halted⟩ := ric_call
    (show cert.prog[32]? = some t_01c8_c32 from rfl) run
  · obtain ⟨_, body, next⟩ := returned
    obtain ⟨_, _, same⟩ := finalized_internal state fork (represented 5) body
    cases same
    have effect := finalized_return _ layout (SFunc.RunCut.uncut next)
    rw [abiBool_canonical, ← finalized_bool] at effect
    exact effect
  · obtain ⟨_, body, _⟩ := halted
    obtain ⟨_, _, impossible⟩ := finalized_internal state fork (represented 5) body
    cases impossible

end DovetailEthereum.Ballot
