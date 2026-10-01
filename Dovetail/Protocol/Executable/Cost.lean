import Dovetail.Protocol.Executable

/-! Bounds for the actual bit-tape machine's charged work. Query serialization
and reply bytes count; a finite-table/oracle implementation's own CPU cost remains
separate, as in `Resources.transition`. Fuel exhaustion is not successful halt. -/
namespace Dovetail.Protocol.Executable
open Resources

def querySize (c : Config) : ℕ := c.queryTape.serialize.length

theorem transition_querySize (code : Resources.Program) (c : Config) (reply : Bits) :
    querySize (transition code c reply) ≤ querySize c + 1 := by
  unfold transition
  split
  · omega
  · split <;>
      simp_all [querySize, Tape.serialize, Tape.write, Tape.left, Tape.right] <;> omega

theorem transition_work_bound (code : Resources.Program) (c : Config) (reply : Bits) :
    (transition code c reply).work ≤ c.work + 1 + querySize c + reply.length := by
  unfold transition
  split
  · omega
  · split <;> simp_all [querySize] <;> omega

theorem nativeStep_querySize (code : Resources.Program) (table : Table) (c : Config) (bit : Fin 2) :
    querySize (nativeStep code table c bit) ≤ querySize c + 1 := by
  unfold nativeStep
  split <;> exact transition_querySize _ _ _

theorem nativeStep_work (code : Resources.Program) (table : Table) (c : Config) (bit : Fin 2) :
    (nativeStep code table c bit).work ≤ c.work + 1 + querySize c + replyBound table := by
  unfold nativeStep
  split
  · rename_i port next heq
    apply (transition_work_bound _ _ _).trans
    have h : (if port = 0 then [decide (bit = 1)] else lookup table port c.queryTape.serialize).length ≤
        replyBound table := by
      split
      · exact replyBound_positive table
      · exact lookup_bound _ _ _
    omega
  · apply (transition_work_bound _ _ _).trans
    simp

def workBound (table : Table) (fuel : ℕ) (c : Config) : ℕ :=
  c.work + fuel * (1 + querySize c + fuel + replyBound table)

theorem runTape_work (code : Resources.Program) (table : Table) (fuel : ℕ)
    (c : Config) (bits : List (Fin 2)) :
    (runTape code table fuel c bits).work ≤ workBound table fuel c := by
  induction fuel generalizing c bits with
  | zero => simp [runTape, workBound]
  | succ fuel ih =>
    have work := nativeStep_work code table c (bits.headD 0)
    have size := nativeStep_querySize code table c (bits.headD 0)
    have next := ih (nativeStep code table c (bits.headD 0)) bits.tail
    have multiplied := Nat.mul_le_mul_left fuel
      (show 1 + querySize (nativeStep code table c (bits.headD 0)) + fuel + replyBound table ≤
          1 + (querySize c + 1) + fuel + replyBound table by omega)
    simp only [runTape, workBound] at next ⊢
    nlinarith

/-- The same bound holds on every supported *semantic* run, proved through the
native interpreter correspondence. -/
theorem execute_work (code : Resources.Program) (table : Table) (fuel : ℕ)
    (c out : Config) (supported : out ∈ (Resources.execute code (oracle table) fuel c).support) :
    out.work ≤ workBound table fuel c := by
  rw [← tape_semantics] at supported
  obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact runTape_work _ _ _ _ _

/-- A concrete, total native example: draw one bit, copy it and halt with it.
All inputs, both random outcomes, and the work budget are covered. -/
def randomBitCode : Resources.Program :=
  [.query 0 1, .readReply 2, .branch 3 4, .halt false, .halt true]

theorem randomBit_zero :
    runTape randomBitCode [] 4 (initialConfig []) [0, 0, 0, 0] =
      {initialConfig [] with
        pc := 3
        tape := ⟨[], [false]⟩
        replyTape := ⟨[], [false]⟩
        queries := 1
        work := 5
        result := some false} := by decide +kernel

theorem randomBit_one :
    runTape randomBitCode [] 4 (initialConfig []) [1, 0, 0, 0] =
      {initialConfig [] with
        pc := 4
        tape := ⟨[], [true]⟩
        replyTape := ⟨[], [true]⟩
        queries := 1
        work := 5
        result := some true} := by decide +kernel

end Dovetail.Protocol.Executable
