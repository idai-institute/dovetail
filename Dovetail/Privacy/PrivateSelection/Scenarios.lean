import Dovetail.Privacy.PrivateSelection.Protocol

namespace Dovetail.Privacy.PrivateSelection.Scenarios
open scoped ENNReal BigOperators
abbrev Row := Bool × Bool
abbrev Data := Database 6 Row

def prediction (candidate : Fin 3) (feature : Bool) : Bool :=
  if candidate = 0 then false else if candidate = 1 then true else feature

def classifier : Query Row 3 := fun candidate row => decide (prediction candidate row.1 = row.2)

def data : Data := ![(false, false), (false, false), (false, false), (true, true), (true, true), (true, true)]
def neighbor : Data := Function.update data 0 (false, true)
def tuning : Tuning := ⟨2, 1, by decide, by decide⟩
def gentle : Tuning := ⟨17, 16, by decide, by decide⟩

theorem scores : score classifier data 0 = 3 ∧ score classifier data 1 = 3 ∧ score classifier data 2 = 6 := by decide +kernel

theorem ticket_counts :
    (tickets (rationalWeights tuning classifier data)).length = 80 ∧
      (tickets (rationalWeights tuning classifier data)).count 2 = 64 ∧
      (tickets (rationalWeights tuning classifier neighbor)).length = 52 := by decide +kernel

theorem accuracy_four_fifths : rationalAnswer tuning classifier data 2 = 4 / 5 := by
  rw [rationalAnswer, sampled_apply]
  have w : rationalWeights tuning classifier data 2 = 64 := by decide +kernel
  have total : (∑ o, rationalWeights tuning classifier data o) = 80 := by decide +kernel
  rw [w, total]
  apply (ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
  norm_num

/-- The second query genuinely depends on the first released classifier. -/
def followup (first : Option (Fin 3)) : Query Row 3 :=
  if first = some 2 then fun candidate row => !(classifier candidate row) else classifier

noncomputable def adaptiveClient : Protocol.Program (API Row 3) (List (Option (Fin 3))) :=
  .call classifier (fun first => .call (followup first) (fun second =>
    .call classifier (fun third => .pure [first, second, third])))

theorem protected_adaptive_client :
    Properties.DifferentialPrivacy (Output := Protocol.PrivateService.State (Query Row 3) (Fin 3) × List (Option (Fin 3))) (2 * tuning.epsilon) 0 (adjacent (N := 6))
      (fun input : Data => Protocol.Program.run (service tuning input 2) adaptiveClient) := by
  exact client_privacy tuning 2 adaptiveClient

/-- Revealing internal ticket totals would destroy every finite pure-DP bound.
Thus the exact sampler proof does not license exposing its allocation size/time. -/
theorem ticket_total_leak (epsilon : ℝ) :
    ¬ Properties.DifferentialPrivacy epsilon 0 (adjacent (N := 6))
      (fun input : Data => PMF.pure (tickets (rationalWeights tuning classifier input)).length) := by
  intro claimed
  have near : adjacent data neighbor := ⟨0, (false, true), rfl⟩
  have bound := claimed.2 data neighbor near {80}
  dsimp only at bound
  rw [ticket_counts.1, ticket_counts.2.2] at bound
  norm_num at bound
end Dovetail.Privacy.PrivateSelection.Scenarios
