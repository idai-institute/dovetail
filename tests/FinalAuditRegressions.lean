import Dovetail.Properties.Transactions
import Dovetail.Participation
import Dovetail.Examples.AssuranceCoverage
import Dovetail.Examples.AuditRepairs.AdaptiveAgreement
import Dovetail.Examples.AuditRepairs.RetainedCoin
import Dovetail.Protocol.PrivacyScope

/-! Semantic discriminators: useful promises accept the intended case and reject
the specific weaker models found in the audits. No imports from audits/. -/
noncomputable section
namespace Dovetail.Tests.FinalAudit
open Properties
open scoped Classical

def participants (_ : Unit) : Set Bool := Set.univ
def prepared (s : ℕ) (_ : Unit) (_ : Bool) : Prop := s = 1
def decision (s : ℕ) (_ : Unit) (_ : Bool) : Option CommitDecision :=
  if 2 ≤ s then some .commit else none

theorem committing_transaction : DistributedAtomicCommitment participants prepared decision
    (fun _ _ _ => True) (fun _ _ => True) id := by
  constructor
  · intro tx i hi t u d le h
    dsimp [decision] at *
    split_ifs at h with ht
    · have hu : 2 ≤ u := by omega
      simpa [hu] using h
  · intro tx t u i hi j hj d e hd he
    simp only [decision, id_eq] at hd he
    split_ifs at hd with ht <;> split_ifs at he with hu <;> simp_all
  · intro tx t i hi h j hj
    have ht : 2 ≤ t := by
      by_contra hn
      simp [decision, hn] at h
    exact ⟨1, by omega, rfl⟩
  · intros; trivial
  · intro tx i _ _; exact ⟨2, .commit, rfl⟩
  · intro tx _ _ i _; exact ⟨2, rfl⟩

theorem abort_everything_rejected : ¬ DistributedAtomicCommitment participants prepared
    (fun _ _ _ => some .abort) (fun _ _ _ => True) (fun _ _ => True) id := by
  intro h
  obtain ⟨t, bad⟩ := h.nontriviality () trivial (fun _ _ => ⟨1, rfl⟩) true (Set.mem_univ _)
  contradiction

example : IrreversibleCompletion (fun s => ∃ d, decision s () true = some d) id :=
  committing_transaction.irreversible_completion () true (Set.mem_univ _) trivial

theorem vanishing_decision_rejected : ¬ DistributedAtomicCommitment participants prepared
    (fun s _ _ => if s = 0 then some .commit else none)
    (fun _ _ _ => True) (fun _ _ => True) id := by
  intro h
  have bad := h.stable () true (Set.mem_univ _) 0 1 .commit (by decide) (by simp)
  simp at bad

theorem staged_visibility_rejected : ¬ Atomicity participants
    (fun t (_ : Unit) i => i = true ∨ 1 ≤ t)
    (fun _ _ => True) (fun _ _ => False) (id : Trace ℕ) := by
  intro h
  have bad := h.2.2.1 0 () trivial false (Set.mem_univ _)
  simp at bad

abbrev subsidizedAbstention : Mechanisms.Sealed 1 where
  Private := Unit
  Report := Unit
  Outcome := Option Unit
  settle r := r 0
  utility _ o _ := if o = none then 1 else 0
  recommend _ _ := .submit ()

theorem zero_ir_does_not_imply_participation : subsidizedAbstention.IndividuallyRational ∧
    ¬ subsidizedAbstention.AbstentionIR := by
  constructor
  · intro values i
    simp [Mechanisms.Sealed.IndividuallyRational, Mechanisms.Sealed.reportUtility,
      Mechanisms.Sealed.honestReports, subsidizedAbstention, Mechanisms.decode]
  · intro h
    have bad := h (fun _ => ()) 0
    norm_num [Mechanisms.Sealed.reportUtility, Mechanisms.Sealed.honestReports,
      subsidizedAbstention, Mechanisms.decode] at bad
    split_ifs at bad <;> norm_num at *

theorem singleton_cannot_make_assurance_succeed (τ : Examples.Assurance.Choices) :
    ¬ Examples.Assurance.Success
      (fun j => if j ∈ ({0} : Finset Examples.Assurance.Player) then τ j else false) :=
  Examples.Assurance.proper_coalition_cannot_fund {0} ⟨1, by simp⟩ τ

example : Examples.AuditRepairs.RetainedCoin.request.required
    Examples.AuditRepairs.RetainedCoin.honest := Examples.AuditRepairs.RetainedCoin.retained_law

example : ¬ Examples.AuditRepairs.AdaptiveAgreement.machine.HonestAtDecisionAgreement
    (Examples.AuditRepairs.AdaptiveAgreement.expected true) :=
  Examples.AuditRepairs.AdaptiveAgreement.earlier_honest_decision_retained
end Dovetail.Tests.FinalAudit
