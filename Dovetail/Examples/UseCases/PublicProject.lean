import Dovetail.Mechanisms.Privacy
import Dovetail.Examples.UseCases.PublicProjectCore

namespace Dovetail.Examples.UseCases.PublicProject
open scoped BigOperators
noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => (0 : Value))
  bound := 4
  bound_nonnegative := by norm_num
  utility_bounded values out i := by
    change |(payoff (values i) out i : ℝ)| ≤ 4
    unfold payoff
    split
    · exact_mod_cast local_bound (values i) (out.2 i)
    · norm_num
  substrate := "Three authenticated residents with values 0..4, project cost 4, each resident escrows 4 and sponsor escrows 4; trusted project execution and atomic ledger; two enabled rounds; no fees."

def deficitReports : Reports := fun _ => some 2

theorem sponsor_is_necessary :
    (settle deficitReports).1 = true ∧ (∑ i, ((settle deficitReports).2 i).val) = 0 ∧
      subsidy (settle deficitReports) = 4 := by decide +kernel

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/Clarke-pivot-truthfulness", mechanism.Dominant⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"participation/ex-post-IR", mechanism.IndividuallyRational⟩,
  ⟨"welfare/efficient-public-project", ∀ values alternative,
    welfare values alternative ≤ welfare values (build (fun i => some (values i)))⟩,
  ⟨"payments/sponsor-inclusive-accounting-identity", ∀ r : Reports,
    (∑ i, residents (settle r) i) + sponsor (settle r) + operator (settle r) = 16⟩,
  ⟨"boundary/external-subsidy-required", (settle deficitReports).1 = true ∧
    (∑ i, ((settle deficitReports).2 i).val) = 0 ∧ subsidy (settle deficitReports) = 4⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dominant
  · exact setup.memory_incentive dominant
  · exact participation
  · exact efficient
  · exact funded_accounting_identity
  · exact sponsor_is_necessary
end Dovetail.Examples.UseCases.PublicProject
