import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Dispatch
import DovetailEthereum.Ballot.Authorization

/-! Exact ABI-decoder results and the public-call authorization bridge. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem signed_less_step {environment : Sevm} {before after : Devm}
    {x y : B256} {stack : List B256} {memory : Mem} {gas : Nat}
    (execution : Ninst.Run environment (St before (x :: y :: stack) memory gas) (.reg .slt) after) :
    ∃ gas', after = St before (B256.sltCheck x y :: stack) memory gas' := by
  obtain ⟨_, run⟩ := of_run_reg execution
  simp only [Rinst.run, Rinst.runCore] at run
  exact St.of_diff (v := B256.sltCheck) (Devm.diffBurn_of_applyBinary run)

/-- The recovered decoder returns the two calldata words and checks uint8
canonicality. It preserves persistent state and memory and cannot halt the frame. -/
theorem decode_attestation {environment : Sevm} {before : Devm} {memory : Mem}
    {gas : Nat} {offset size returnTag : B256} {tail : List B256} {outcome : Outcome}
    (execution : SFunc.Run cert.prog environment
      (St before (offset :: size :: returnTag :: tail) memory gas) t_0616_c34 outcome) :
    ∃ gas', outcome = .returned (St before
      (Sevm.dataWord environment (offset + 32) :: Sevm.dataWord environment offset :: tail) memory gas') ∧
      Sevm.dataWord environment (offset + 32) =
        (Sevm.dataWord environment (offset + 32) &&& 255) := by
  have run := SFunc.Run.cut execution
  unfold t_0616_c34 at run
  winv 7 at run
  obtain ⟨_, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := signed_less_step step
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  unfold t_0629_c34 at run
  winv 15 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨canonical, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  have validChoice := B256.eq_of_eqCheck_ne_zero canonical
  unfold t_0641_c34 at run
  winv 10 at run
  obtain ⟨gas', returned⟩ := ric_ret run
  refine ⟨gas', ?_, ?_⟩
  · have same := Seg.done.inj returned
    simpa only [show Bytes.toB256 [32] = (32 : B256) from rfl, List.set_cons_zero, List.set_cons_succ] using same
  · simpa only [show Bytes.toB256 [32] = (32 : B256) from rfl,
      show Bytes.toB256 [255] = (255 : B256) from rfl] using validChoice

/-- Successful dispatch through the actual ABI decoder enforces a canonical uint8
choice even when the caller supplied arbitrary bytes. -/
theorem runtime_attest_canonical {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) :
    Sevm.dataWord environment 36 = (Sevm.dataWord environment 36 &&& 255) := by
  obtain ⟨_, run⟩ := attest_dispatch codeMatches emptyStack selector execution
  have run := SFunc.Run.cut run
  unfold t_017b_c40 at run
  winv 6 at run
  obtain ⟨_, decoded | halted⟩ := ric_call
    (show cert.prog[34]? = some t_0616_c34 from rfl) run
  · obtain ⟨_, decoded, _⟩ := decoded
    have canonical := (decode_attestation decoded).choose_spec.2
    simpa only [show Bytes.toB256 [4] = (4 : B256) from rfl,
      show (4 : B256) + 32 = (36 : B256) from rfl] using canonical
  · obtain ⟨_, decoded, _⟩ := halted
    obtain ⟨_, impossible, _⟩ := decode_attestation decoded
    cases impossible

/-- Every successful public attest call authenticates its caller against a
registered address in the original storage, even for arbitrary calldata. This
composes the exact dispatcher, ABI decoder and internal authorization proofs. -/
theorem runtime_attest_authorized {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (fork : SupportedFork environment.benvStat.fork)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) :
    ∃ slot ∈ ([1, 2, 3] : List B256),
      environment.caller = (before.getStorVal environment.currentTarget slot).toAdr := by
  obtain ⟨_, run⟩ := attest_dispatch codeMatches emptyStack selector execution
  have run := SFunc.Run.cut run
  unfold t_017b_c40 at run
  winv 6 at run
  obtain ⟨_, decoded | halted⟩ := ric_call
    (show cert.prog[34]? = some t_0616_c34 from rfl) run
  · obtain ⟨middle, decoded, run⟩ := decoded
    obtain ⟨_, state, _⟩ := decode_attestation decoded
    cases state
    unfold t_0189_c40 at run
    winv 2 at run
    obtain ⟨_, returned | halted⟩ := ric_call
      (show cert.prog[35]? = some t_0204_c35 from rfl) run
    · obtain ⟨_, body, _⟩ := returned
      exact attest_entry_authorized fork body
    · obtain ⟨_, body, _⟩ := halted
      exact attest_entry_authorized fork body
  · obtain ⟨_, decoded, _⟩ := halted
    obtain ⟨_, impossible, _⟩ := decode_attestation decoded
    cases impossible

end DovetailEthereum.Ballot
