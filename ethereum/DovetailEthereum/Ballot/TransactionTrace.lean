import DovetailEthereum.Ballot.Transaction

/-! Model and tally correspondence for actual transaction-message traces. -/

namespace DovetailEthereum.Ballot

open Jaune Blanc
open private run_append from DovetailEthereum.Ballot.Trace

/-- Actual zero-value transaction messages at the proved contract, with ambient storage preserved. -/
inductive TransactionTrace (address : Adr) :
    Jaune.State → List (Msg × MsgCallOutput) → Jaune.State → Prop where
  | nil (world) : TransactionTrace address world [] world
  | ambient {before after final entries}
      (same : before.getStor address = after.getStor address)
      (tail : TransactionTrace address after entries final) :
      TransactionTrace address before entries final
  | call {msg post output rest final}
      (target : msg.currentTarget = address)
      (fork : SupportedFork msg.benv.stat.fork)
      (bytes : msg.code = code)
      (installed : msg.benv.state.getCode address = code)
      (zero : msg.value = 0)
      (noncreation : msg.target.isNone = false)
      (noAuthorizations : msg.tenv.stat.auths.isEmpty = true)
      (codeAddress : msg.codeAddress = some address)
      (ordinary : ¬ msg.benv.stat.rules.isPrecomp address)
      (processed : processMessageCall msg = .ok (post, output))
      (tail : TransactionTrace address post rest final) :
      TransactionTrace address msg.benv.state ((msg, output) :: rest) final

/-- Extract committed attestations from transaction outputs. -/
def transactionTraceCalls (entries : List (Msg × MsgCallOutput)) : List Dovetail.Ethereum.Ballot.Attestation :=
  entries.flatMap fun entry => committedCalls entry.1 entry.2

/-- Transaction processing and rollback compose into exactly the abstract registry history. -/
theorem transaction_trace_refinement {address : Adr} {before after : Jaune.State}
    {entries : List (Msg × MsgCallOutput)}
    (trace : TransactionTrace address before entries after)
    (config : Dovetail.Ethereum.Ballot.Config) (configured : ∃ chain, config.Valid chain)
    (state : Dovetail.Ethereum.Ballot.State) (represented : StorageAt config state address before) :
    StorageAt config (Dovetail.Ethereum.Ballot.run config state (transactionTraceCalls entries)) address after := by
  induction trace generalizing state with
  | nil => exact represented
  | ambient same _ ih =>
      apply ih state
      intro slot
      rw [← same]
      exact represented slot
  | @call msg post output rest final target fork bytes installed zero noncreation noAuthorizations codeAddress ordinary processed _ ih =>
      have initial : Represents config state (initSevm msg) (initDevm msg) := by
        intro slot
        change (msg.benv.state.getStor msg.currentTarget).get slot = _
        rw [target]
        exact represented slot
      have next := transaction_refinement config state msg post output configured fork bytes
        (by rw [target]; exact installed) zero noncreation noAuthorizations
        (by rw [target]; exact codeAddress) (by rw [target]; exact ordinary) initial processed
      rw [target] at next
      change StorageAt config (Dovetail.Ethereum.Ballot.run config state
        (committedCalls msg output ++ transactionTraceCalls rest)) address final
      rw [run_append]
      exact ih _ next

/-- A finalized actual transaction trace has the certified maximal tally with the specified tie break
when one participant attests only independently certified tallies. -/
theorem finalized_transaction_tally {address : Adr} {before after : Jaune.State}
    {entries : List (Msg × MsgCallOutput)} (trace : TransactionTrace address before entries after)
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
    let result := Dovetail.Ethereum.Ballot.run config {} (transactionTraceCalls entries)
    StorageAt config result address after ∧
      result.choice.val < config.choices ∧
      (∀ choice < config.choices,
        Dovetail.Consensus.UnanimousBallot.score (ballots result.root) choice ≤
          Dovetail.Consensus.UnanimousBallot.score (ballots result.root) result.choice.val) ∧
      (∀ choice < config.choices,
        Dovetail.Consensus.UnanimousBallot.score (ballots result.root) choice =
          Dovetail.Consensus.UnanimousBallot.score (ballots result.root) result.choice.val →
        result.choice.val ≤ choice) := by
  have represented := transaction_trace_refinement trace config configured {} initial
  refine ⟨represented, Dovetail.Ethereum.Ballot.finalized_tally config (transactionTraceCalls entries)
    honest ballots ?_ ((finalized_iff represented).mp finalized)⟩
  intro call member sender
  obtain ⟨entry, present, member⟩ := List.mem_flatMap.mp member
  unfold committedCalls at member
  split at member
  · have same := List.mem_singleton.mp member
    subst call
    exact policy entry present sender
  · simp only [List.not_mem_nil] at member

end DovetailEthereum.Ballot
