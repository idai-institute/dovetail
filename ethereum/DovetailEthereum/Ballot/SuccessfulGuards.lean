import DovetailEthereum.Ballot.Decoder
import Batteries.Tactic.OpenPrivate

/-! Length guards derived from actual successful execution, without a calldata-size bound. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift
open private signed_less_step from DovetailEthereum.Ballot.Decoder

/-- A successful runtime frame passes the dispatcher's unsigned minimum-length check. -/
theorem runtime_length_guard {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (execution : Exec 0 environment before (.ok after)) :
    B256.ltCheck environment.data.length.toB256 4 = 0 := by
  obtain ⟨entry, lookup, execution⟩ := runtime_lift codeMatches execution
  have entryEq : entry = t_0000_c0 := Option.some.inj (lookup.symm.trans rfl)
  subst entry
  have run := SFunc.Run.cut execution
  rw [St.self emptyStack rfl] at run
  unfold t_0000_c0 at run
  winv 7 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  unfold t_0010_c0 at run
  winv 6 at run
  rcases ric_branch run with ⟨guard, _, _⟩ | ⟨_, _, run⟩
  · exact guard
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim

/-- A successful ABI decoder passes its signed payload-length check. -/
theorem decoder_length_guard {environment : Sevm} {before : Devm} {memory : Mem}
    {gas : Nat} {offset size returnTag : B256} {tail : List B256} {outcome : Outcome}
    (execution : SFunc.Run cert.prog environment
      (St before (offset :: size :: returnTag :: tail) memory gas) t_0616_c34 outcome) :
    B256.sltCheck (size - offset) 64 = 0 := by
  have run := SFunc.Run.cut execution
  unfold t_0616_c34 at run
  winv 7 at run
  obtain ⟨_, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := signed_less_step step
  winv 2 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨guard, _, _⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  · exact B256.eq_of_eqCheck_ne_zero guard

/-- An arbitrary successful attest call passes both actual length guards. -/
theorem runtime_attest_length_guards {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) :
    B256.ltCheck environment.data.length.toB256 4 = 0 ∧
      B256.sltCheck (environment.data.length.toB256 - 4) 64 = 0 := by
  refine ⟨runtime_length_guard codeMatches emptyStack execution, ?_⟩
  obtain ⟨_, run⟩ := attest_dispatch codeMatches emptyStack selector execution
  have run := SFunc.Run.cut run
  unfold t_017b_c40 at run
  winv 6 at run
  obtain ⟨_, decoded | halted⟩ := ric_call
    (show cert.prog[34]? = some t_0616_c34 from rfl) run
  · obtain ⟨_, decoded, _⟩ := decoded
    exact decoder_length_guard decoded
  · obtain ⟨_, decoded, _⟩ := halted
    exact decoder_length_guard decoded

end DovetailEthereum.Ballot
