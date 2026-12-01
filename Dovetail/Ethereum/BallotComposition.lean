import Dovetail.Ethereum.Ballot
import Dovetail.Consensus.UnanimousBallot

/-! Composition of the Ethereum registry model with the public-ballot tally. -/

namespace Dovetail.Ethereum.Ballot

/-- If one account only attests certified tallies, finalization selects a maximal
choice with the specified tie break. Certificate validation and account control
are explicit premises at the off-chain/on-chain boundary. -/
theorem finalized_tally (c : Config) (calls : List Attestation) (honest : Participant)
    (ballots : Word → List Nat)
    (policy : ∀ a ∈ calls, a.sender = c.participants honest →
      Consensus.UnanimousBallot.tally c.choices (ballots a.root) = some a.choice.val)
    (finalized : (run c {} calls).Finalized) :
    let result := run c {} calls
    result.choice.val < c.choices ∧
    (∀ choice < c.choices,
      Consensus.UnanimousBallot.score (ballots result.root) choice ≤
        Consensus.UnanimousBallot.score (ballots result.root) result.choice.val) ∧
    (∀ choice < c.choices,
      Consensus.UnanimousBallot.score (ballots result.root) choice =
        Consensus.UnanimousBallot.score (ballots result.root) result.choice.val →
      result.choice.val ≤ choice) := by
  have selected := finalized_policy c calls honest
    (fun root choice => Consensus.UnanimousBallot.tally c.choices (ballots root) = some choice.val)
    policy finalized
  obtain ⟨bound, maximal⟩ := Consensus.UnanimousBallot.tally_valid _ _ _ selected
  exact ⟨bound, maximal, Consensus.UnanimousBallot.tally_tie_break _ _ _ selected⟩

end Dovetail.Ethereum.Ballot
