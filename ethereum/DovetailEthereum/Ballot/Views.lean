import DovetailEthereum.Ballot.Cert
import Blanc.Lift.Silent

/-! State preservation for every recovered getter and its internal continuations. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc.Lift

/-- All getter entries and their transitive internal continuations, excluding attest. -/
def viewEntries : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 32, 33, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49]

/-- The getter entry set is closed and contains only state-preserving instructions. -/
theorem views_silent : SilentSet cert.prog viewEntries = true := by decide +kernel

/-- Every successful getter-entry run preserves every account's persistent state.
This segment theorem does not yet characterize the ABI return bytes. -/
theorem view_preserves_state {index : Nat} {entry : SFunc} {environment : Sevm}
    {before : Devm} {outcome : Outcome} (member : index ∈ viewEntries)
    (lookup : cert.prog[index]? = some entry)
    (execution : SFunc.Run cert.prog environment before entry outcome) :
    outcome.devm.state = before.state := by
  have checked := (List.all_eq_true.mp views_silent) index member
  rw [lookup] at checked
  simp only [Bool.and_eq_true] at checked
  exact SFunc.Run.state_of_silent views_silent checked.1 checked.2 execution

end DovetailEthereum.Ballot
