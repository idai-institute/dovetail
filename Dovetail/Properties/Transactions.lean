import Dovetail.Properties.Trace

/-! Transaction contract components. Canonical atomic commitment includes stable
consistent decisions, commit validity (all participants prepared), nontrivial
commit when the declared failure-free opportunity holds, and termination under
its declared progress assumptions. Atomic visibility of effects is an additional
application obligation, not synonymous with deciding commit. -/
namespace Dovetail.Properties
open Temporal
variable {S Tx Player : Type}

inductive CommitDecision where
  | commit
  | abort
  deriving DecidableEq

/-- Participant-indexed atomic commitment. Validity remembers prior preparation;
it does not demand that a committed process still be in its prepared state.
Safety applies throughout the trace. Requester-fixed progress assumptions select
when termination and failure-free commit are required. -/
structure DistributedAtomicCommitment (participants : Tx → Set Player)
    (prepared : S → Tx → Player → Prop)
    (decision : S → Tx → Player → Option CommitDecision)
    (progress : Tx → Player → Trace S → Prop)
    (failureFree : Tx → Trace S → Prop) (ρ : Trace S) : Prop where
  stable : ∀ tx i, i ∈ participants tx → ∀ t u d, t ≤ u →
    decision (ρ t) tx i = some d → decision (ρ u) tx i = some d
  agreement : ∀ tx t u i, i ∈ participants tx → ∀ j, j ∈ participants tx → ∀ d e,
    decision (ρ t) tx i = some d → decision (ρ u) tx j = some e → d = e
  validity : ∀ tx t i, i ∈ participants tx → decision (ρ t) tx i = some .commit →
    ∀ j ∈ participants tx, ∃ u ≤ t, prepared (ρ u) tx j
  failureFree_progress : ∀ tx, failureFree tx ρ → ∀ i ∈ participants tx, progress tx i ρ
  termination : ∀ tx i, i ∈ participants tx → progress tx i ρ →
    ∃ t d, decision (ρ t) tx i = some d
  nontriviality : ∀ tx, failureFree tx ρ →
    (∀ i ∈ participants tx, ∃ t, prepared (ρ t) tx i) →
    ∀ i ∈ participants tx, ∃ t, decision (ρ t) tx i = some .commit

/-- The termination and stability fields together give irreversible completion
for each participant whose declared progress condition holds. -/
theorem DistributedAtomicCommitment.irreversible_completion
    {participants : Tx → Set Player} {prepared : S → Tx → Player → Prop}
    {decision : S → Tx → Player → Option CommitDecision}
    {progress : Tx → Player → Trace S → Prop} {failureFree : Tx → Trace S → Prop}
    {ρ : Trace S} (h : DistributedAtomicCommitment participants prepared decision progress failureFree ρ)
    (tx : Tx) (i : Player) (hi : i ∈ participants tx) (hp : progress tx i ρ) :
    IrreversibleCompletion (fun s => ∃ d, decision s tx i = some d) ρ := by
  constructor
  · exact h.termination tx i hi hp
  · rintro t u le ⟨d, hd⟩
    exact ⟨d, h.stable tx i hi t u d le hd⟩

/-- Failure-free abort propagation follows from consistency and termination. -/
theorem DistributedAtomicCommitment.abort_propagation
    {participants : Tx → Set Player} {prepared : S → Tx → Player → Prop}
    {decision : S → Tx → Player → Option CommitDecision}
    {progress : Tx → Player → Trace S → Prop} {failureFree : Tx → Trace S → Prop}
    {ρ : Trace S} (h : DistributedAtomicCommitment participants prepared decision progress failureFree ρ)
    (tx : Tx) (healthy : failureFree tx ρ) (i : Player) (hi : i ∈ participants tx)
    (t : ℕ) (abort : decision (ρ t) tx i = some .abort) :
    ∀ j ∈ participants tx, ∃ u, decision (ρ u) tx j = some .abort := by
  intro j hj
  obtain ⟨u, d, hd⟩ := h.termination tx j hj (h.failureFree_progress tx healthy j hj)
  have eq := h.agreement tx t u i hi j hj .abort d abort hd
  exact ⟨u, eq ▸ hd⟩

def StableDecisions (committed aborted : Tx → S → Prop) (ρ : Trace S) : Prop :=
  ∀ tx t u, t ≤ u →
    (committed tx (ρ t) → committed tx (ρ u)) ∧
    (aborted tx (ρ t) → aborted tx (ρ u))

/-- Stable decisions lift same-instant exclusivity to the whole run. -/
theorem stable_exclusive_across_time {committed aborted : Tx → S → Prop} {ρ : Trace S}
    (stable : StableDecisions committed aborted ρ)
    (exclusive : ExclusiveAtEachInstant committed aborted ρ) :
    ExclusiveResolution committed aborted ρ := by
  intro t u tx h
  rcases le_total t u with htu | hut
  · exact exclusive u tx ⟨(stable tx t u htu).1 h.1, h.2⟩
  · exact exclusive t tx ⟨h.1, (stable tx u t hut).2 h.2⟩

/-- `Atomicity` with decisions that never change. Effects then persist after a
commit, never appear after an abort, and the outcome is exclusive over time.
Staged implementations whose effects lag the decision need a refinement mapping
instead; see `GlobalAtomicTransaction`. -/
structure DurableAtomicity (participants : Tx → Set Player)
    (effect : S → Tx → Player → Prop) (committed aborted : Tx → S → Prop)
    (ρ : Trace S) : Prop where
  atomic : Atomicity participants effect committed aborted ρ
  stable : StableDecisions committed aborted ρ

namespace DurableAtomicity
variable {participants : Tx → Set Player} {effect : S → Tx → Player → Prop}
  {committed aborted : Tx → S → Prop} {ρ : Trace S}

/-- After a durable commit, every participant retains its transaction effect at every later time. -/
theorem effects_persist (h : DurableAtomicity participants effect committed aborted ρ)
    (tx : Tx) (t u : ℕ) (le : t ≤ u) (commit : committed tx (ρ t)) :
    ∀ i ∈ participants tx, effect (ρ u) tx i :=
  h.atomic.2.2.1 u tx ((h.stable tx t u le).1 commit)

/-- After a durable abort, no participant has the transaction effect at any later time. -/
theorem no_effect_after_abort (h : DurableAtomicity participants effect committed aborted ρ)
    (tx : Tx) (t u : ℕ) (le : t ≤ u) (abort : aborted tx (ρ t)) :
    ∀ i ∈ participants tx, ¬ effect (ρ u) tx i :=
  (h.atomic.2.2.2 u tx ((h.stable tx t u le).2 abort)).2

/-- Durable atomicity prevents commit and abort from occurring anywhere on the same transaction trace. -/
theorem exclusive (h : DurableAtomicity participants effect committed aborted ρ) :
    ExclusiveResolution committed aborted ρ :=
  stable_exclusive_across_time h.stable fun t tx both =>
    (h.atomic.2.2.2 t tx both.2).1 both.1
end DurableAtomicity

/-- `canCommit` must describe a real progress opportunity (for example all
prepared and failure-free), fixed by the request. It is not selected by the
candidate to be false. Preparedness must retain the relevant vote history. -/
structure GlobalCommitmentContract (participants : Tx → Set Player)
    (prepared : S → Tx → Player → Prop)
    (started committed aborted canCommit : Tx → S → Prop) (ρ : Trace S) : Prop where
  stable : StableDecisions committed aborted ρ
  exclusive : ExclusiveResolution committed aborted ρ
  valid : ∀ tx t, committed tx (ρ t) → ∀ i ∈ participants tx, prepared (ρ t) tx i
  terminates : TransactionResolution started committed aborted ρ
  nontrivial : ∀ tx, LeadsTo (canCommit tx) (committed tx) ρ

/-- Applications with an atomic exposed state additionally require all effects
and their decision to appear together. Staged implementations need a refinement
mapping that hides tentative effects; commitment agreement alone is insufficient. -/
structure GlobalAtomicTransaction (participants : Tx → Set Player)
    (prepared effect : S → Tx → Player → Prop)
    (started committed aborted canCommit : Tx → S → Prop) (ρ : Trace S) : Prop
    extends GlobalCommitmentContract participants prepared started committed aborted canCommit ρ where
  effects : Atomicity participants effect committed aborted ρ

/-- Protocol-level coverage rules out an impossible advertised commit opportunity. -/
def GlobalCommitmentOn (transactions : Set Tx) (runs : Set (Trace S))
    (participants : Tx → Set Player) (prepared : S → Tx → Player → Prop)
    (started committed aborted canCommit : Tx → S → Prop) : Prop :=
  runs.Nonempty ∧ (∀ tx ∈ transactions, ∃ ρ ∈ runs, ∃ t, canCommit tx (ρ t)) ∧
    ∀ ρ ∈ runs, GlobalCommitmentContract participants prepared started committed aborted canCommit ρ
end Dovetail.Properties
