import Dovetail.Mechanisms.Privacy
import Dovetail.Examples.UseCases.HousingCore

namespace Dovetail.Examples.UseCases.Housing
noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => (0 : Preference))
  bound := 2
  bound_nonnegative := by norm_num
  utility_bounded values out i := by
    change |(payoff (values i) (out i) : ℝ)| ≤ 2
    exact_mod_cast payoff_bounded (values i) (out i)
  substrate := "Three authenticated enrolled residents and three indivisible houses; all six strict rankings; fixed priority 0,1,2; default ranking on silence; trusted binding allocation; ordinal score 2-rank."

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/strategyproof-ranking", mechanism.Dominant⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"allocation/no-double-assignment", ∀ r : Reports, Feasible (settle r)⟩,
  ⟨"welfare/Pareto-efficient", ∀ (values : Player → Preference) (alternative : Allocation),
    Feasible alternative →
    (∀ i, payoff (values i) (settle (fun j => some (values j)) i) ≤ payoff (values i) (alternative i)) →
    ∀ i, payoff (values i) (alternative i) = payoff (values i) (settle (fun j => some (values j)) i)⟩,
  ⟨"boundary/priority-does-not-prevent-envy",
    payoff 0 (settle (fun _ => some 0) 2) < payoff 0 (settle (fun _ => some 0) 0)⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact dominant
  · exact setup.memory_incentive dominant
  · exact feasible
  · exact pareto_efficient
  · exact priority_causes_envy
end Dovetail.Examples.UseCases.Housing
