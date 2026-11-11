import Dovetail.Mechanisms.Privacy
import Dovetail.Mechanisms.Sealed

/-! Three residents choose one of five sites. The mechanism chooses their median;
missing reports use a publicly fixed default site 2. Utility is negative travel
distance, so the protocol makes no zero-outside-option participation claim. -/
namespace Dovetail.Examples.UseCases.FacilityLocation
open scoped BigOperators
open Mechanisms
abbrev Player := Fin 3
abbrev Site := Fin 5
abbrev Reports := Player → Option Site

def median (a b c : Site) : Site := max (min a b) (min (max a b) c)
def choose (r : Reports) : Site := median ((r 0).getD 2) ((r 1).getD 2) ((r 2).getD 2)
def distance (a b : Site) : ℕ := max a.val b.val - min a.val b.val
def payoff (peak location : Site) : ℚ := -(distance peak location : ℚ)
abbrev mechanism : Sealed 3 :=
  ⟨Site, Site, Site, choose, fun values out i => payoff (values i) out, fun _ peak => .submit peak⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem report_dominance : ∀ (peak : Site) (r : Reports) (i : Player) (d : Option Site),
    payoff peak (choose (Function.update r i d)) ≤
      payoff peak (choose (Function.update r i (some peak))) := by
  intro peak r i d
  fin_cases peak <;> fin_cases i <;> revert r d <;> decide +kernel

theorem dominant : mechanism.Dominant := fun values r i d => report_dominance (values i) r i d

def travel (values : Player → Site) (location : Site) : ℕ := ∑ i, distance (values i) location

theorem minimum_total_travel : ∀ (values : Player → Site) (alternative : Site),
    travel values (choose (fun i => some (values i))) ≤ travel values alternative := by decide +kernel

/-- With two truthful sites, any third report leaves the facility between them. -/
theorem two_resident_robustness : ∀ (sites : Player → Site) (i j : Player), i ≠ j →
    min (sites i) (sites j) ≤ median (sites 0) (sites 1) (sites 2) ∧
      median (sites 0) (sites 1) (sites 2) ≤ max (sites i) (sites j) := by decide +kernel

theorem payoff_bounded : ∀ peak location : Site, |payoff peak location| ≤ 4 := by decide +kernel

noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => (0 : Site))
  bound := 4
  bound_nonnegative := by norm_num
  utility_bounded values out _ := by
    change |(payoff _ out : ℝ)| ≤ 4
    exact_mod_cast payoff_bounded _ out
  substrate := "Three authenticated residents, five sites, default site 2 on abstention, trusted sealed collection and atomic location choice, two enabled rounds, utility is negative distance."

def peaks : Player → Site := ![0, 0, 3]
def squaredTravel (values : Player → Site) (location : Site) : ℕ := ∑ i, (distance (values i) location)^2

theorem quadratic_objective_differs :
    squaredTravel peaks 1 < squaredTravel peaks (choose (fun i => some (peaks i))) := by decide +kernel

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"incentives/truthful-location", mechanism.Dominant⟩,
  ⟨"incentives/arbitrary-memory-deviations", setup.MemoryIncentive⟩,
  ⟨"welfare/minimum-total-distance", ∀ values alternative,
    travel values (choose (fun i => some (values i))) ≤ travel values alternative⟩,
  ⟨"adversaries/two-resident-interval", ∀ (sites : Player → Site) (i j : Player), i ≠ j →
    min (sites i) (sites j) ≤ median (sites 0) (sites 1) (sites 2) ∧
      median (sites 0) (sites 1) (sites 2) ≤ max (sites i) (sites j)⟩,
  ⟨"boundary/quadratic-welfare-is-different", squaredTravel peaks 1 <
    squaredTravel peaks (choose (fun i => some (peaks i)))⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact dominant
  · exact setup.memory_incentive dominant
  · exact minimum_total_travel
  · exact two_resident_robustness
  · exact quadratic_objective_differs
end Dovetail.Examples.UseCases.FacilityLocation
