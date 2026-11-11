import Dovetail.Examples.PrivateSelection
import Dovetail.Protocol.Assumptions

noncomputable section
namespace Dovetail.Examples.PrivateSelection
open Privacy.PrivateSelection
open Privacy.PrivateSelection.Scenarios
open Verification

structure Subject where
  answers : Data → Query Row 3 → PMF (Fin 3)
  observed : Data → PMF PublicResult

def premises : List (Premise Subject) := [
  ⟨"sampling/exact-private-randomness", "Every response uses the proved exact rational-weight distribution and fresh private randomness. Integer ticket counts, workspace, random coins and timing are not released.",
    fun s => ∀ input q, s.answers input q = rationalAnswer tuning q input⟩,
  ⟨"execution/budgeted-complete-public-view", "The observer sees exactly the persistent two-token service's full query/reply/refusal log and client output; queries receive no other access to the database and no reset replenishes this budget.",
    fun s => ∀ input, s.observed input = Protocol.Program.run
      (Protocol.PrivateService.service s.answers input 2) adaptiveClient⟩]

def privacyArgument : Argument Subject premises where
  name := "privacy/deployed-adaptive-transcript"
  description := "The actual entire observed transcript satisfies pure differential privacy for replacement of one complete record."
  dependencies := ["sampling/exact-private-randomness", "execution/budgeted-complete-public-view"]
  known := by simp [premises]
  conclusion s := Properties.DifferentialPrivacy (2 * tuning.epsilon) 0 adjacent s.observed
  proof s evidence := by
    have samplers : ∀ input q, s.answers input q = rationalAnswer tuning q input :=
      evidence premises[0] (by simp [premises]) (by simp [premises])
    have runs : ∀ input, s.observed input = Protocol.Program.run
        (Protocol.PrivateService.service s.answers input 2) adaptiveClient :=
      evidence premises[1] (by simp [premises]) (by simp [premises])
    have same : s.observed = actual := by
      funext input
      rw [runs]
      have sa : s.answers = fun input q => rationalAnswer tuning q input := funext (fun input => funext (samplers input))
      rw [sa]
      rfl
    rw [same]
    exact protected_adaptive_client

abbrev assurance : Assurance bundle where
  Subject := Subject
  premises := premises
  established := [⟨"mathematics/query-sensitivity", "Replacing one complete record changes every candidate's score by at most one; this is proved for all Boolean query families.",
    ∀ q : Query Row 3, Sensitive (adjacent (N := 6)) (fun input o => (score q input o : ℝ)) 1,
    sensitivity⟩]
  arguments := [privacyArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := ⟨⟨fun input q => rationalAnswer tuning q input, actual⟩,
    by intro p hp; simp [premises] at hp; rcases hp with rfl | rfl <;> dsimp only <;> intros <;> rfl⟩
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def randomnessPackage : AssumptionPackage premises :=
  ⟨"exact-hidden-randomness", "Private exact sampling with no sampler side-channel output.",
    ["sampling/exact-private-randomness"], by decide, by simp [premises]⟩
def servicePackage : AssumptionPackage premises :=
  ⟨"persistent-private-query-service", "Complete mediation through a persistent, nonresetting budgeted API.",
    ["execution/budgeted-complete-public-view"], by decide, by simp [premises]⟩
def assumptionAudit : AssumptionAudit bundle := ⟨assurance, [randomnessPackage, servicePackage], by decide⟩
end Dovetail.Examples.PrivateSelection
