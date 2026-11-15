import Dovetail.ThreatContext
import Dovetail.Privacy.Specification
import Dovetail.Examples.UseCases.RandomizedResponse

/-! A requester-owned interface for a binary survey. Candidate honest code may
vary; participant types, raw action ports, the collector, environment, utility
and horizon are fixed. The requested law implies privacy and accuracy. This
example reuses the existing verified survey as one satisfying candidate. -/
noncomputable section
namespace Dovetail.Requests.BinarySurvey
open Examples.UseCases.RandomizedResponse
open Verification
open scoped ENNReal

/-- Symmetric replacement of the sole participant's complete binary record. -/
def neighbors : Privacy.Adjacency Bool where
  domain := Set.univ
  neighbors x y := x ≠ y
  symmetric := fun _ _ h => Ne.symm h
  in_domain _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  meaningful := ⟨false, true, Bool.false_ne_true, Bool.false_ne_true⟩

def request : FixedInterfaceRequest 1 where
  arena := arena
  context := context
  substrate := model.substrate
  required candidate := ∀ input : Bool,
    (arena.run (fun _ => input) candidate environment 1).map History.current =
      (response input).map some

def specification : Specification 1 := request.specification

/-- Any satisfying candidate has DP for its actual collector state. The law is
that of the fixed arena and environment, not a separately supplied ideal output. -/
theorem candidate_privacy (candidate : arena.Profile) (meets : request.required candidate) :
    neighbors.DifferentialPrivacy (Real.log 3) 0
      (fun input => (arena.run (fun _ => input) candidate environment 1).map History.current) := by
  have h := Properties.differential_postprocess (fun _ _ : Bool => True) response
    (fun b => some b) (Real.log 3) 0 privacy
  refine ⟨h.1, ?_⟩
  intro x y _ event
  dsimp only
  rw [meets x, meets y]
  exact h.2 x y trivial event

theorem candidate_accuracy (candidate : arena.Profile) (meets : request.required candidate)
    (input : Bool) :
    ((arena.run (fun _ => input) candidate environment 1).map History.current) (some input) = 3 / 4 := by
  rw [meets input]
  change ((response input).map (fun b : Bool => (Option.some b : Option Bool))) (Option.some input) = _
  rw [PMF.map_apply, tsum_eq_single input]
  · simp [accuracy]
  · intro b different
    simp [Option.some.injEq, Ne.symm different]

/-- The whole collector log also meets the reviewed symmetric DP contract. -/
theorem reviewed_collector_privacy : neighbors.DifferentialPrivacy (Real.log 3) 0 transcript :=
  ⟨transcript_privacy.1, fun x y _ => transcript_privacy.2 x y trivial⟩

abbrev bundle : Bundle 1 := specification.bundle (request.model honest)

theorem certificate : Certificate bundle := request.certificate honest (fun input => actual_arena (fun _ => input))
end Dovetail.Requests.BinarySurvey
