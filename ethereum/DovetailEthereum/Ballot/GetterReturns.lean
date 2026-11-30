import DovetailEthereum.Ballot.Entry
import Blanc.Lift.AccumulatedWalk

/-! ABI return words are read from the exact memory written by the runtime. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift Blanc.Lift.AccumulatedWalk

/-- The shared return tail emits the complete word stored at the free pointer. -/
theorem word_return_tail {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} (value : B256)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment
      (St before (160 :: tail) (memory.write 128 value.toBytes) gas)
      t_00e0_c2 (.halted after)) :
    after.output = value.toBytes := by
  have written : FpM 128 160 (memory.write 128 value.toBytes) := layout.write_out value
  have run := SFunc.Run.cut execution
  unfold t_00e0_c2 at run
  winv 3 at run
  simp only [show (Bytes.toB256 [64]).toNat = 64 from rfl] at run
  rw [written.fp, B256.toB256_toBytes, written.read_self (by decide : 64 + 32 ≤ 160)] at run
  winv 4 at run
  cases run with
  | last terminal =>
      have result := (ri_return terminal).1
      change after.output = ((memory.write 128 value.toBytes).read 128 32).1 at result
      exact result.trans (layout.readback 128 value)

/-- The bytes32 return wrapper emits exactly the word supplied by its getter. -/
theorem word_return {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} (value : B256)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment
      (St before (value :: tail) memory gas) t_013b_c5 (.halted after)) :
    after.output = value.toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_013b_c5 at run
  winv 3 at run
  simp only [show (Bytes.toB256 [64]).toNat = 64 from rfl] at run
  rw [layout.fp, B256.toB256_toBytes, layout.read_self (by decide : 64 + 32 ≤ 96)] at run
  winv 6 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[2]? = some t_00e0_c2 from rfl) run
  exact word_return_tail value layout (SFunc.RunCut.uncut run)

/-- The address return wrapper emits exactly the low 160 bits in a full ABI word. -/
theorem address_return {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} (value : B256)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment
      (St before (value :: tail) memory gas) t_00cc_c1 (.halted after)) :
    after.output = (value &&& (2 ^ 160 - 1 : Nat).toB256).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_00cc_c1 at run
  winv 3 at run
  simp only [show (Bytes.toB256 [64]).toNat = 64 from rfl] at run
  rw [layout.fp, B256.toB256_toBytes, layout.read_self (by decide : 64 + 32 ≤ 96)] at run
  winv 12 at run
  exact word_return_tail _ layout (SFunc.RunCut.uncut run)

/-- The uint8 return wrapper emits exactly the low byte in a full ABI word. -/
theorem byte_return {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} (value : B256)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment
      (St before (value :: tail) memory gas) t_00fd_c3 (.halted after)) :
    after.output = (value &&& 255).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_00fd_c3 at run
  winv 3 at run
  simp only [show (Bytes.toB256 [64]).toNat = 64 from rfl] at run
  rw [layout.fp, B256.toB256_toBytes, layout.read_self (by decide : 64 + 32 ≤ 96)] at run
  winv 9 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[2]? = some t_00e0_c2 from rfl) run
  exact word_return_tail _ layout (SFunc.RunCut.uncut run)

/-- The Boolean return wrapper emits a canonical zero-or-one ABI word. -/
theorem bool_return {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} (value : B256)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment
      (St before (value :: tail) memory gas) t_0122_c4 (.halted after)) :
    after.output = (B256.eqCheck (B256.eqCheck value 0) 0).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_0122_c4 at run
  winv 3 at run
  simp only [show (Bytes.toB256 [64]).toNat = 64 from rfl] at run
  rw [layout.fp, B256.toB256_toBytes, layout.read_self (by decide : 64 + 32 ≤ 96)] at run
  winv 8 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[2]? = some t_00e0_c2 from rfl) run
  exact word_return_tail _ layout (SFunc.RunCut.uncut run)

/-- The finalized getter's Boolean continuation uses the same canonical ABI encoding. -/
theorem finalized_return {environment : Sevm} {before after : Devm} {memory : Mem}
    {gas : Nat} {tail : List B256} (value : B256)
    (layout : FpM 128 96 memory)
    (execution : SFunc.Run cert.prog environment
      (St before (value :: tail) memory gas) t_0122_c39 (.halted after)) :
    after.output = (B256.eqCheck (B256.eqCheck value 0) 0).toBytes := by
  have run := SFunc.Run.cut execution
  unfold t_0122_c39 at run
  winv 3 at run
  simp only [show (Bytes.toB256 [64]).toNat = 64 from rfl] at run
  rw [layout.fp, B256.toB256_toBytes, layout.read_self (by decide : 64 + 32 ≤ 96)] at run
  winv 8 at run
  obtain ⟨_, run⟩ := ric_jump (by simp) (show cert.prog[33]? = some t_00e0_c33 from rfl) run
  exact word_return_tail _ layout (SFunc.RunCut.uncut run)

end DovetailEthereum.Ballot
