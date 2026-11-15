import Dovetail.Examples.LeaderElection
import Dovetail.Protocol.CertificateBuilders

/-! The leader-election event is measured under this bundle's own arena run.
This synchronous sampling service draws four fresh independent coins per failed
round. It is not an asynchronous Byzantine agreement protocol. -/
noncomputable section
namespace Dovetail.Examples.LeaderElection
open Verification MeasureTheory
open scoped ENNReal

abbrev arena : Arena 4 where
  State := Option (Fin 4)
  Event := Unit
  Action _ := Unit
  EnvAction := Unit
  PrivateType _ := Unit
  View _ := Unit
  EnvView := Unit
  initial _ := PMF.pure none
  step s _ _ := (next s).map fun s' => (s', [])
  observe _ _ := ()
  envObserve _ := ()

def honest : arena.Profile := fun _ _ _ => PMF.pure ()
def service : arena.Environment := fun _ => PMF.pure ()

theorem arena_next (θ : arena.Types) (h : arena.Hist) :
    (arena.next θ honest service h).map History.current = next (History.current h) := by
  simp only [Arena.next, honest, service, PMF.pure_bind, independent_pure]
  simp only [arena, PMF.map_comp]
  exact PMF.map_id _

theorem arena_rounds (θ : arena.Types) (t : ℕ) :
    (arena.run θ honest service t).map History.current = rounds t := by
  induction t with
  | zero => simp [Arena.run, arena, rounds, PMF.pure_map]
  | succ t ih =>
    have step : (arena.run θ honest service (t + 1)).map History.current =
        (arena.run θ honest service t).bind (fun h => next (History.current h)) := by
      simp only [Arena.run, PMF.map_bind]
      congr 1
      funext h
      exact arena_next θ h
    rw [step, rounds]
    simpa only [PMF.bind_map, Function.comp_def] using
      congrArg (fun law => law.bind next) ih

local instance : MeasurableSpace arena.Hist := ⊤
local instance : MeasurableSpace (Option (Fin 4)) := ⊤

theorem arena_failure_after (θ : arena.Types) (t : ℕ) :
    (arena.run θ honest service t).toMeasure {h | History.current h = none} =
      ((3 : ℝ≥0∞) / 4) ^ t := by
  have measurableCurrent : Measurable (History.current : arena.Hist → Option (Fin 4)) :=
    measurable_of_countable _
  change (arena.run θ honest service t).toMeasure
    ((History.current : arena.Hist → Option (Fin 4)) ⁻¹' {none}) = _
  rw [← PMF.toMeasure_map_apply _ _ _ measurableCurrent (measurableSet_singleton none),
    arena_rounds, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), failure_after]

theorem arena_almost_sure_termination (θ : arena.Types) :
    Probability.infiniteRun arena θ honest service
      {path | ∀ t, History.current (path t) = none} = 0 := by
  apply Probability.perpetual_failure_zero _ _ {h | History.current h = none}
    (by trivial) ((3 : ℝ≥0∞) / 4) ?_ ?_
  · apply (ENNReal.div_lt_iff (by norm_num) (by simp)).2; norm_num
  · intro t
    rw [Probability.finiteLaw_arena, arena_failure_after]

abbrev context : OperationalContext arena where
  prior := PMF.pure (fun _ => ())
  environments := {service}
  environments_nonempty := ⟨service, rfl⟩
  horizon := 4
  utility _ _ _ := 0
  outside _ _ := 0
  integrable := by intros; simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev model : Model 4 := ⟨arena, context, honest,
  "A synchronous sampling service supplies fresh independent fair coins each round. Winner states absorb; no crashes, Byzantine coin choice, or incentive claim."⟩

abbrev bundle : Bundle 4 where
  model := model
  requirements := [
    ⟨"semantics/arena-to-sampling-law", ∀ θ t, (model.arena.run θ model.honest service t).map
      History.current = rounds t⟩,
    ⟨"probability/finite-failure", ∀ θ t, (model.arena.run θ model.honest service t).toMeasure
      {h | History.current h = none} = ((3 : ℝ≥0∞) / 4) ^ t⟩,
    ⟨"progress/almost-sure-termination", ∀ θ, Probability.infiniteRun model.arena θ model.honest service
      {path | ∀ t, History.current (path t) = none} = 0⟩]
  nonempty := by simp
  unique_names := by decide

theorem certificate : Certificate bundle := by
  apply certify_cons arena_rounds
  apply certify_cons arena_failure_after
  apply certify_cons arena_almost_sure_termination
  exact certify_nil
end Dovetail.Examples.LeaderElection
