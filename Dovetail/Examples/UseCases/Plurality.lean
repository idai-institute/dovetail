import Dovetail.Mechanisms.Privacy
import Dovetail.Examples.UseCases.HousingCore
import Dovetail.Mechanisms.Execution

/-! Three voters choose among three candidates. Ballots are authenticated and
single-use; abstention casts no vote. The highest tally wins with fixed candidate
priority 0,1,2. Rankings are private preferences, not an assumption of honesty. -/
namespace Dovetail.Examples.UseCases.Plurality
open scoped BigOperators
open Mechanisms
abbrev Player := Fin 3
abbrev Candidate := Fin 3
abbrev Preference := Housing.Preference
abbrev Reports := Player → Option Candidate

def tally (r : Reports) (candidate : Candidate) : ℕ := ∑ i, if r i = some candidate then 1 else 0
def choose (r : Reports) : Candidate :=
  if tally r 1 > tally r 0 then
    if tally r 2 > tally r 1 then 2 else 1
  else if tally r 2 > tally r 0 then 2 else 0

abbrev mechanism : Sealed 3 :=
  ⟨Preference, Candidate, Candidate, choose, fun values out i => Housing.payoff (values i) out,
    fun _ preference => .submit (Housing.order preference 0)⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem maximum_tally : ∀ (r : Reports) (candidate : Candidate), tally r candidate ≤ tally r (choose r) := by
  decide +kernel

theorem majority_wins : ∀ (r : Reports) (candidate : Candidate), 2 ≤ tally r candidate → choose r = candidate := by
  decide +kernel

theorem no_extra_votes : ∀ r : Reports, (∑ c, tally r c) ≤ 3 := by decide +kernel

def preferences : Player → Preference := ![3,0,4]
def truthful : Player → Message Candidate := fun i => .submit (Housing.order (preferences i) 0)
def strategic : Player → Message Candidate := ![.submit 2, .submit 0, .submit 2]

theorem truthful_result : mechanism.reportUtility preferences (fun i => decode (truthful i)) 0 = 0 := by
  decide +kernel

theorem strategic_result : mechanism.reportUtility preferences (fun i => decode (strategic i)) 0 = 1 := by
  decide +kernel

theorem manipulation_only_changes_one_ballot : ∀ i : Player, i ≠ 0 → strategic i = truthful i := by decide +kernel

theorem actual_truthful_payoff :
    (mechanism.arena.run preferences (mechanism.fixedProfile truthful) mechanism.service 2).map
      (fun h => mechanism.terminalUtility preferences (History.current h) 0) = PMF.pure 0 := by
  rw [mechanism.fixed_utility_law, truthful_result]

theorem actual_strategic_payoff :
    (mechanism.arena.run preferences (mechanism.fixedProfile strategic) mechanism.service 2).map
      (fun h => mechanism.terminalUtility preferences (History.current h) 0) = PMF.pure 1 := by
  rw [mechanism.fixed_utility_law, strategic_result]

noncomputable def setup : mechanism.Setup where
  prior := PMF.pure (fun _ => (0 : Preference))
  bound := 2
  bound_nonnegative := by norm_num
  utility_bounded values out i := by
    change |(Housing.payoff (values i) out : ℝ)| ≤ 2
    exact_mod_cast Housing.payoff_bounded (values i) out
  substrate := "Three authenticated voters and three candidates; six strict preference rankings; absent ballot abstains; fixed candidate tie priority; sealed ballots and trusted atomic tally; no sybils or voter coercion modeled."

noncomputable def extra : List (Verification.Requirement setup.model) := [
  ⟨"election/maximum-tally", ∀ (r : Reports) (candidate : Candidate), tally r candidate ≤ tally r (choose r)⟩,
  ⟨"election/majority-wins", ∀ (r : Reports) (candidate : Candidate), 2 ≤ tally r candidate → choose r = candidate⟩,
  ⟨"integrity/at-most-three-votes", ∀ r : Reports, (∑ c, tally r c) ≤ 3⟩,
  ⟨"boundary/manipulation-is-unilateral", ∀ i : Player, i ≠ 0 → strategic i = truthful i⟩,
  ⟨"boundary/actual-truthful-zero-payoff",
    (mechanism.arena.run preferences (mechanism.fixedProfile truthful) mechanism.service 2).map
      (fun h => mechanism.terminalUtility preferences (History.current h) 0) = PMF.pure 0⟩,
  ⟨"boundary/actual-strategic-positive-payoff",
    (mechanism.arena.run preferences (mechanism.fixedProfile strategic) mechanism.service 2).map
      (fun h => mechanism.terminalUtility preferences (History.current h) 0) = PMF.pure 1⟩]
noncomputable def bundle := setup.privateBundle extra (by decide)
theorem certificate : Verification.Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact maximum_tally
  · exact majority_wins
  · exact no_extra_votes
  · exact manipulation_only_changes_one_ballot
  · exact actual_truthful_payoff
  · exact actual_strategic_payoff
end Dovetail.Examples.UseCases.Plurality
