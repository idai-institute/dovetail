import Dovetail.Mechanisms.Privacy
import Dovetail.Examples.UseCases.ProcurementCore

namespace Dovetail.Examples.UseCases.Procurement
open scoped BigOperators
noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => (0 : Cost))
  bound := 4
  bound_nonnegative := by norm_num
  utility_bounded values out i := by
    change |(payoff (values i) out i : ℝ)| ≤ 4
    exact_mod_cast payoff_bounded (values i) out i
  substrate := "Three fixed authenticated suppliers; buyer escrows 4; trusted sealed admission and atomic payment for verified delivery; two enabled rounds; zero fees."

def ringCosts : Player → Cost := ![0, 1, 4]
def ringReports : Reports := ![some 0, none, some 4]
theorem bidding_ring_profit :
    mechanism.reportUtility ringCosts ringReports 0 >
      mechanism.reportUtility ringCosts (fun i => some (ringCosts i)) 0 ∧
    mechanism.reportUtility ringCosts ringReports 1 = 0 := by decide +kernel

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/truthful-reverse-auction", mechanism.Dominant⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"participation/supplier-IR", mechanism.IndividuallyRational⟩,
  ⟨"allocation/lowest-admitted-cost", ∀ r i, winner r = some i →
    ∃ cost, r i = some cost ∧ ∀ j c, r j = some c → cost ≤ c⟩,
  ⟨"payments/funded-accounting-identity", ∀ out : Outcome, buyer out + ∑ i, supplier out i = 4⟩,
  ⟨"boundary/profitable-bidding-ring", mechanism.reportUtility ringCosts ringReports 0 >
    mechanism.reportUtility ringCosts (fun i => some (ringCosts i)) 0 ∧
      mechanism.reportUtility ringCosts ringReports 1 = 0⟩]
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
  · exact accounting_identity
  · exact bidding_ring_profit
end Dovetail.Examples.UseCases.Procurement
