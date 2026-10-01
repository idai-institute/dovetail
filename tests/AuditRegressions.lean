import Dovetail.Properties.Trace
import Dovetail.Protocol.Verification

namespace DovetailAuditTests
open Dovetail

theorem impossible_contract_rejected (runs : Set (Trace Unit)) :
    ¬ Properties.Satisfies runs ⟨fun _ => False, fun _ => False⟩ := by
  rintro ⟨⟨_, _, impossible⟩, _⟩
  exact impossible

theorem empty_byzantine_family_rejected :
    ¬ Properties.ByzantineResistance (Player := Fin 1) 0
      (fun _ => (∅ : Set (Trace Unit))) (fun _ _ => False) := by
  intro h
  exact Set.not_nonempty_empty (h ∅ (by simp)).1

theorem empty_complexity_family_rejected :
    ¬ Properties.ComplexityBound (fun _ => (∅ : Set (Trace Unit))) (fun _ => 0) (fun _ => 1) := by
  rintro ⟨c, n₀, _, h⟩
  exact Set.not_nonempty_empty (h n₀ le_rfl).1

theorem unreachable_advertised_request_rejected (runs : Set (Trace Unit)) :
    ¬ Properties.AvailabilityOn ({()} : Set Unit) runs (fun _ _ => False) (fun _ _ => True) := by
  rintro ⟨_, reach, _⟩
  obtain ⟨_, _, _, impossible⟩ := reach () (by simp)
  exact impossible

theorem quiet_trace_permitted (ρ : Trace Unit) :
    Properties.Availability (Request := Unit) (fun _ _ => False) (fun _ _ => False) ρ := by
  intro _ _ impossible
  exact impossible.elim

theorem negative_incentive_error_rejected {n : ℕ} (M : Verification.Model n)
    (idle : (i : Fin n) → M.arena.Action i) : ¬ M.Incentive idle (-1) := by
  intro h
  have := h.1
  norm_num at this

theorem causal_blame_of_honest_run_rejected {Player S : Type}
    (M : Properties.RepairModel Player S) (blamed : Trace S → Set (Finset Player))
    (correct : Properties.CounterfactualAccountability M blamed) (C : Finset Player) :
    C ∉ blamed (M.execute M.honest) := by
  intro h
  exact M.honest_safe ((correct.2 M.honest C).mp h).1

theorem empty_causal_repair_rejected {Player S : Type}
    (M : Properties.RepairModel Player S) (blamed : Trace S → Set (Finset Player))
    (correct : Properties.CounterfactualAccountability M blamed)
    (actual : (i : Player) → M.Behavior i) : ∅ ∉ blamed (M.execute actual) := by
  intro h
  exact M.empty_not_minimal actual ((correct.2 actual ∅).mp h)

theorem unrepairable_violation_rejected {Player S : Type}
    (M : Properties.RepairModel Player S) (blamed : Trace S → Set (Finset Player))
    (actual : (i : Player) → M.Behavior i) (bad : M.violation (M.execute actual))
    (unrepairable : ∀ C, M.violation (M.execute (M.repair actual C))) :
    ¬ Properties.CounterfactualAccountability M blamed := by
  intro correct
  obtain ⟨C, member⟩ := correct.1 actual bad
  exact ((correct.2 actual C).mp member).2.1 (unrepairable C)

end DovetailAuditTests

open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailAuditTests && !info.isUnsafe then
      let (_, axioms) := ((CollectAxioms.collect name).run env).run {}
      for ax in axioms.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected audit regression axiom {ax} in {name}"
