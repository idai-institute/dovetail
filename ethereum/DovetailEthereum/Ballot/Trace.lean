import DovetailEthereum.StorageSteps
import DovetailEthereum.Ballot.Settlement
import Dovetail.Ethereum.BallotComposition

/-! Composition of settled EVM messages with the registry and certified tally. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc

/-- The registry representation at a fixed deployed address, independent of the
frame's caller, gas, calldata and local machine state. -/
def StorageAt (config : Dovetail.Ethereum.Ballot.Config) (state : Dovetail.Ethereum.Ballot.State)
    (address : Adr) (world : Jaune.State) : Prop :=
  ∀ slot : B256, (world.getStor address).get slot =
    (Dovetail.Ethereum.Ballot.storage config state slot.toNat).toB256

/-- A trace of actual settled calls at a fixed address. The `ambient` case permits
other chain activity only when it preserves this account's storage. Every call
uses the exact runtime and an explicitly supported EVM fork. -/
inductive MessageTrace (address : Adr) :
    Jaune.State → List (Msg × Devm) → Jaune.State → Prop where
  | nil (world) : MessageTrace address world [] world
  | ambient {before after final entries}
      (same : before.getStor address = after.getStor address)
      (tail : MessageTrace address after entries final) :
      MessageTrace address before entries final
  | call {msg post rest final}
      (target : msg.currentTarget = address)
      (fork : SupportedFork msg.benv.stat.fork)
      (bytes : msg.code = code)
      (codeAddress : msg.codeAddress = some address)
      (ordinary : ¬ msg.benv.stat.rules.isPrecomp address)
      (preserved : msg.value = 0 ∨ State.Protected msg.benv.state address)
      (processed : processMessage msg = .ok post)
      (tail : MessageTrace address post.state rest final) :
      MessageTrace address msg.benv.state ((msg, post) :: rest) final

/-- The abstract call sequence extracted from clean settled attestations. -/
def traceCalls (entries : List (Msg × Devm)) : List Dovetail.Ethereum.Ballot.Attestation :=
  entries.flatMap fun entry => settledCalls entry.1 entry.2

private theorem run_append (config : Dovetail.Ethereum.Ballot.Config)
    (state : Dovetail.Ethereum.Ballot.State) (left right : List Dovetail.Ethereum.Ballot.Attestation) :
    Dovetail.Ethereum.Ballot.run config state (left ++ right) =
      Dovetail.Ethereum.Ballot.run config (Dovetail.Ethereum.Ballot.run config state left) right := by
  induction left generalizing state with
  | nil => rfl
  | cons call rest ih => exact ih _

/-- Any finite trace of actual EVM messages has exactly the registry state reached
by its clean attestations. Rejected calls and unrelated storage-preserving chain
activity do not affect the result. -/
theorem trace_refinement {address : Adr} {before after : Jaune.State}
    {entries : List (Msg × Devm)}
    (trace : MessageTrace address before entries after)
    (config : Dovetail.Ethereum.Ballot.Config)
    (configured : ∃ chain, config.Valid chain)
    (state : Dovetail.Ethereum.Ballot.State)
    (represented : StorageAt config state address before) :
    StorageAt config (Dovetail.Ethereum.Ballot.run config state (traceCalls entries)) address after := by
  induction trace generalizing state with
  | nil => exact represented
  | ambient same _ ih =>
      apply ih state
      intro slot
      rw [← same]
      exact represented slot
  | @call msg post rest final target fork bytes codeAddress ordinary preserved processed _ ih =>
      have initial : Represents config state (initSevm msg) (initDevm msg) := by
        intro slot
        change (msg.benv.state.getStor msg.currentTarget).get slot = _
        rw [target]
        exact represented slot
      have next := message_refinement config state msg post configured fork bytes
        (by rw [target]; exact codeAddress) (by rw [target]; exact ordinary)
        (by rw [target]; exact preserved) initial processed
      have atAddress : StorageAt config (Dovetail.Ethereum.Ballot.run config state
          (settledCalls msg post)) address post.state := by
        intro slot
        rw [← target]
        exact next slot
      change StorageAt config (Dovetail.Ethereum.Ballot.run config state
        (settledCalls msg post ++ traceCalls rest)) address final
      rw [run_append]
      exact ih _ atAddress

/-- Finalization in a represented world means each of the three packed signer
bytes is set; it does not rely on an RPC's interpretation of a Solidity getter. -/
def StorageFinalized (address : Adr) (world : Jaune.State) : Prop :=
  ∀ i : Dovetail.Ethereum.Ballot.Participant,
    Dovetail.Ethereum.Ballot.signerByte ((world.getStor address).get 5).toNat i = 1

/-- At represented storage, on-chain signer bytes and model finalization agree. -/
theorem finalized_iff {config : Dovetail.Ethereum.Ballot.Config}
    {state : Dovetail.Ethereum.Ballot.State} {address : Adr} {world : Jaune.State}
    (represented : StorageAt config state address world) :
    StorageFinalized address world ↔ state.Finalized := by
  have atFive := represented 5
  change (world.getStor address).get 5 = (Dovetail.Ethereum.Ballot.packedResult state).toB256 at atFive
  unfold StorageFinalized Dovetail.Ethereum.Ballot.State.Finalized
  rw [atFive, B256.toNat_toB256_of_lt (by
    have bound := Dovetail.Ethereum.Ballot.packed_bound state; omega)]
  simp only [Dovetail.Ethereum.Ballot.packed_signer]
  constructor <;> intro flags i <;> specialize flags i <;> cases h : state.signed i <;> simp_all [Dovetail.Ethereum.Ballot.boolWord]

/-- If one roster account signs only independently certified tallies, a finalized
actual EVM message trace selects a maximal-scoring choice with the specified
smallest-index tie break. Account control and certificate policy remain explicit. -/
theorem finalized_trace_tally {address : Adr} {before after : Jaune.State}
    {entries : List (Msg × Devm)} (trace : MessageTrace address before entries after)
    (config : Dovetail.Ethereum.Ballot.Config) (configured : ∃ chain, config.Valid chain)
    (initial : StorageAt config {} address before)
    (honest : Dovetail.Ethereum.Ballot.Participant)
    (ballots : Dovetail.Ethereum.Ballot.Word → List Nat)
    (policy : ∀ entry ∈ entries,
      (observedCall (initSevm entry.1)).sender = config.participants honest →
      Dovetail.Consensus.UnanimousBallot.tally config.choices
        (ballots (observedCall (initSevm entry.1)).root) =
          some (observedCall (initSevm entry.1)).choice.val)
    (finalized : StorageFinalized address after) :
    let result := Dovetail.Ethereum.Ballot.run config {} (traceCalls entries)
    StorageAt config result address after ∧
      result.choice.val < config.choices ∧
      (∀ choice < config.choices,
        Dovetail.Consensus.UnanimousBallot.score (ballots result.root) choice ≤
          Dovetail.Consensus.UnanimousBallot.score (ballots result.root) result.choice.val) ∧
      (∀ choice < config.choices,
        Dovetail.Consensus.UnanimousBallot.score (ballots result.root) choice =
          Dovetail.Consensus.UnanimousBallot.score (ballots result.root) result.choice.val →
        result.choice.val ≤ choice) := by
  have represented := trace_refinement trace config configured {} initial
  refine ⟨represented, Dovetail.Ethereum.Ballot.finalized_tally config (traceCalls entries)
    honest ballots ?_ ((finalized_iff represented).mp finalized)⟩
  intro call member sender
  obtain ⟨entry, present, member⟩ := List.mem_flatMap.mp member
  unfold settledCalls at member
  split at member
  · have same := List.mem_singleton.mp member
    subst call
    exact policy entry present sender
  · simp only [List.not_mem_nil] at member

end DovetailEthereum.Ballot
