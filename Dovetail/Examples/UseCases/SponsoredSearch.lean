import Dovetail.Mechanisms.Privacy
import Dovetail.Examples.UseCases.SponsoredSearchCore

namespace Dovetail.Examples.UseCases.SponsoredSearch
open scoped BigOperators
noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => (0 : Value))
  bound := 8
  bound_nonnegative := by norm_num
  utility_bounded values out i := by
    change |(payoff (values i) out i : ℝ)| ≤ 8
    unfold payoff
    exact_mod_cast local_bound (values i) (out.1 i) (out.2 i)
  substrate := "Three authenticated enrolled advertisers; values/bids 0..4, two slots with click weights 2 and 1, priority by index, default zero bid; each escrows 8; trusted delivery of clicks and atomic VCG settlement; no fees."

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/VCG-truthfulness", mechanism.Dominant⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"participation/ex-post-IR", mechanism.IndividuallyRational⟩,
  ⟨"allocation/no-double-slot", ∀ b : Bids, Feasible (clicks b)⟩,
  ⟨"welfare/efficient-slot-allocation", ∀ (values : Bids) (alternative : Allocation), Feasible alternative →
    welfare values alternative ≤ welfare values (clicks values)⟩,
  ⟨"payments/funded-accounting-identity", ∀ out : Outcome, (∑ i, wallet out i) + platform out = 24⟩,
  ⟨"boundary/GSP-bid-shading", gspPayoff witnessValues shadedBids 0 >
    gspPayoff witnessValues witnessValues 0⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dominant
  · exact setup.memory_incentive dominant
  · exact participation
  · exact feasible
  · exact efficient
  · exact accounting_identity
  · exact GSP_not_truthful
end Dovetail.Examples.UseCases.SponsoredSearch
