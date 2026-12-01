import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Refinement
import DovetailEthereum.Ballot.Views

/-! Safety for arbitrary calldata and for every public runtime selector. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc Blanc.Lift

private theorem address_bound (address : Adr) : address.toNat < 2 ^ 160 := by
  unfold Adr.toNat
  apply Nat.or_lt_two_pow
  · exact Nat.shiftLeft_lt_of_lt (UInt32.toNat_lt _)
  · exact lt_trans B128.toNat_lt (by decide +kernel : 2 ^ 128 < 2 ^ 160)

private theorem address_word (address : Adr) : address.toNat.toB256 = address.toB256 := by
  apply B256.toNat_inj
  rw [B256.toNat_toB256_of_lt (by have bound := address_bound address; omega)]
  simp only [Adr.toNat, Adr.toB256, B256.toNat, B128.toNat, UInt64.toNat_zero,
    Nat.zero_shiftLeft, Nat.zero_or, UInt32.toNat_toUInt64]

/-- Read the model fields from the actual EVM frame. The choice is total on
arbitrary bytes; a successful decoder separately proves its canonicality. -/
def observedCall (environment : Sevm) : Dovetail.Ethereum.Ballot.Attestation where
  sender := ⟨environment.caller.toNat, address_bound _⟩
  root := ⟨(Sevm.dataWord environment 4).toNat, B256.toNat_lt _⟩
  choice := ⟨(Sevm.dataWord environment 36).toNat % 256, Nat.mod_lt _ (by decide)⟩
  value := ⟨environment.value.toNat, B256.toNat_lt _⟩
  writable := !environment.isStatic

/-- Arbitrary successful calldata with the attest selector refines the model
under the fields read from that very frame; acceptance is a conclusion. -/
theorem arbitrary_attestation_refinement
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (environment : Sevm) (before after : Devm)
    (configured : ∃ chain, config.Valid chain) (fork : SupportedFork environment.benvStat.fork)
    (frame : FrameStart before) (represented : Represents config state environment before)
    (codeMatches : environment.code = code)
    (selector : Sevm.selector environment = (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) :
    Dovetail.Ethereum.Ballot.Accepts config state (observedCall environment) ∧
      Represents config (Dovetail.Ethereum.Ballot.step config state (observedCall environment)) environment after := by
  apply attestation_fields_refinement config state (observedCall environment) environment before after
    configured fork frame represented codeMatches selector
  · exact (address_word _).symm
  · exact (toB256_toNat _).symm
  · rfl
  · exact (toB256_toNat _).symm
  · have canonical := runtime_attest_canonical codeMatches frame.1 selector execution
    apply B256.toNat_inj
    change (Sevm.dataWord environment 36).toNat =
      ((Sevm.dataWord environment 36).toNat % 256).toB256.toNat
    rw [B256.toNat_toB256_of_lt (by have bound := Nat.mod_lt (Sevm.dataWord environment 36).toNat (by decide : 0 < 256); omega)]
    exact (congrArg B256.toNat canonical).trans (mask_byte _)
  · exact execution

/-- Every successful call with a different selector preserves every account's
persistent state. This includes all getters and excludes unknown-selector success. -/
theorem runtime_other_preserves_state {environment : Sevm} {before after : Devm}
    (codeMatches : environment.code = code) (emptyStack : before.stack = [])
    (other : Sevm.selector environment ≠ (0xd1143450 : B256))
    (execution : Exec 0 environment before (.ok after)) : after.state = before.state := by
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
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact (SFunc.RunCutP.false_of_noOk run (by decide +kernel)).elim
  unfold t_001a_c0 at run
  winv 8 at run
  rcases ric_branch run with ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact SFunc.Run.state_of_silent (S := viewEntries) views_silent
      (by decide +kernel) (by decide +kernel) (SFunc.RunCut.uncut run)
  unfold t_002b_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[38]? = some t_016a_c38 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact view_preserves_state (by decide +kernel : 38 ∈ viewEntries) rfl (SFunc.RunCut.uncut run)
  unfold t_0036_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[39]? = some t_0173_c39 from rfl) run with
    ⟨_, _, run⟩ | ⟨_, _, run⟩
  swap
  · exact view_preserves_state (by decide +kernel : 39 ∈ viewEntries) rfl (SFunc.RunCut.uncut run)
  unfold t_0041_c0 at run
  winv 4 at run
  rcases ric_branchTo (by simp) (show cert.prog[40]? = some t_017b_c40 from rfl) run with
    ⟨_, _, run⟩ | ⟨selected, _, _⟩
  · exact SFunc.Run.state_of_silent (S := viewEntries) views_silent
      (by decide +kernel) (by decide +kernel) (SFunc.RunCut.uncut run)
  · have same := B256.eq_of_eqCheck_ne_zero selected
    exact (other same.symm).elim

/-- A successful frame either performs its observed attest transition or leaves
all persistent storage unchanged. No calldata shape or caller trust is assumed. -/
theorem runtime_refinement
    (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (environment : Sevm) (before after : Devm)
    (configured : ∃ chain, config.Valid chain) (fork : SupportedFork environment.benvStat.fork)
    (frame : FrameStart before) (represented : Represents config state environment before)
    (codeMatches : environment.code = code)
    (execution : Exec 0 environment before (.ok after)) :
    if Sevm.selector environment = (0xd1143450 : B256) then
      Dovetail.Ethereum.Ballot.Accepts config state (observedCall environment) ∧
        Represents config (Dovetail.Ethereum.Ballot.step config state (observedCall environment)) environment after
    else Represents config state environment after := by
  split
  · exact arbitrary_attestation_refinement config state environment before after configured fork
      frame represented codeMatches ‹_› execution
  · have unchanged := runtime_other_preserves_state codeMatches frame.1 ‹_› execution
    change RepresentsWorld config state environment after.state
    rw [unchanged]
    exact represented

end DovetailEthereum.Ballot
