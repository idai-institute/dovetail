import Dovetail.Examples.SealedAuction
import Dovetail.Protocol.Network
import Dovetail.ContinuousBayesian
import Dovetail.Sequential

noncomputable section
namespace DovetailPipelineTests
open Dovetail
open scoped Classical

/-- A silent service supplies no enabled rounds, so the logical-round deadline
    cannot be interpreted as an arbitrary-scheduler or wall-clock guarantee. -/
theorem disabled_service_stalls (values : Examples.Auction.arena.Types) :
    (Examples.Auction.arena.run values Examples.Auction.honest
      (fun _ => PMF.pure false) 3).map History.current = PMF.pure Examples.Auction.initial := by
  simp [Arena.run, Arena.next, Examples.Auction.arena, Examples.Auction.honest,
    Examples.Auction.transition, independent_pure, PMF.pure_bind, PMF.pure_map]

theorem malformed_report_is_rejected :
    Examples.Auction.admit none .malformed = none := rfl

#check Examples.Auction.release_reveals

def threatGame : FiniteExtensive 1 where
  Node := Fin 5
  nodes := inferInstance
  Action := fun _ => Bool
  actions := fun _ => inferInstance
  Info := fun _ => Fin 5
  initial := PMF.pure 0
  turn s := if s.val < 2 then some 0 else none
  observe _ s := s
  chance s := PMF.pure s
  transition _ s action := PMF.pure
    (if s = 0 then (if action then 1 else 2) else (if action then 4 else 3))
  horizon := 2
  terminalUtility s _ := if s = 2 then 2 else if s = 4 then 1 else 0

def exitPolicy : threatGame.Profile := fun _ _ => PMF.pure false

def offPath : threatGame.Decision 0 := ⟨(1, (1 : Fin 5)), by
  refine ⟨by decide, ?_⟩
  refine ⟨fun _ _ => PMF.pure true, (1 : Fin 5), ?_, ?_⟩
  · constructor <;> rfl
  · simp [FiniteExtensive.run, FiniteExtensive.next, threatGame, PMF.pure_bind]⟩

/-- Even though the candidate never takes the branch, its losing continuation
    cannot satisfy sequential rationality there. The continuation uses actual transitions. -/
theorem rejects_noncredible_offpath (assessment : threatGame.Assessment)
    (profile : assessment.profile = exitPolicy)
    (belief : assessment.belief 0 offPath = PMF.pure (1 : Fin 5)) :
    ¬ assessment.SequentialRational threatGame := by
  intro rational
  have bound := rational 0 offPath (fun _ => PMF.pure true)
  rw [belief, profile] at bound
  norm_num [FiniteUtility.expected, FiniteExtensive.continuation, FiniteExtensive.next,
    threatGame, offPath, exitPolicy, PMF.pure_bind, PMF.pure_apply,
    apply_ite ENNReal.toReal, Fin.sum_univ_succ] at bound
  have turn : threatGame.turn (1 : Fin 5) = some 0 := rfl
  rw [turn] at bound
  simp only [Function.update_self, exitPolicy, PMF.pure_bind] at bound
  have good : threatGame.transition 0 (1 : Fin 5) true = PMF.pure (4 : Fin 5) := rfl
  have bad : threatGame.transition 0 (1 : Fin 5) false = PMF.pure (3 : Fin 5) := rfl
  rw [good, bad] at bound
  have value (s : Fin 5) : threatGame.terminalUtility s 0 =
      if s = 2 then 2 else if s = 4 then 1 else 0 := rfl
  simp_rw [value] at bound
  change (∑ x : Fin 5, ((PMF.pure (4 : Fin 5)) x).toReal *
      (if x = 2 then (2 : ℝ) else if x = 4 then 1 else 0)) ≤
    (∑ x : Fin 5, ((PMF.pure (3 : Fin 5)) x).toReal *
      (if x = 2 then (2 : ℝ) else if x = 4 then 1 else 0)) at bound
  norm_num [PMF.pure_apply, apply_ite ENNReal.toReal, Fin.sum_univ_succ, Fin.ext_iff, show (4 : Fin 5).val = 4 from rfl, show (3 : Fin 5).val = 3 from rfl] at bound


def threatAssessment : threatGame.Assessment where
  profile := exitPolicy
  belief _ point := PMF.pure (point.val.2 : Fin 5)
  supported i point s hs := by
    have eq : s = point.val.2 := by simpa using hs
    subst s
    obtain ⟨σ, node, cell, _⟩ := point.property.2
    have observed : node = point.val.2 := cell.2
    exact ⟨by simpa only [observed] using cell.1, rfl⟩

theorem rejects_actual_noncredible_assessment :
    ¬ threatAssessment.SequentialEquilibrium threatGame := by
  intro equilibrium
  exact rejects_noncredible_offpath threatAssessment rfl rfl equilibrium.2.1

end DovetailPipelineTests

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked := 0
  let mut state : Lean.CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailPipelineTests && !info.isUnsafe then
      let (_, nextState) := ((Lean.CollectAxioms.collect name).run env).run state
      state := nextState
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected pipeline regression axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Pipeline regression audit passed for {checked} declarations."
