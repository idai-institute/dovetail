import Dovetail.Privacy.Specification
import Dovetail.Privacy.Computational
import Dovetail.Sampling

/-! Two misleading privacy claims that the reviewed packages expose: dropping
the secret from the observer, and keeping only one direction of adjacency. -/
noncomputable section
namespace Dovetail.Examples.AuditExtensions.Privacy
open scoped ENNReal

def secretLaw (secret : Bool) : PMF (Unit × Bool) := PMF.pure ((), secret)

theorem narrow_view_private : Properties.PerfectPrivacy
    (fun secret => (secretLaw secret).map Prod.fst) (fun _ _ => True) := by
  intro x y _
  simp [secretLaw, PMF.pure_map]

theorem full_view_not_private : ¬ Properties.PerfectPrivacy secretLaw (fun _ _ => True) := by
  intro h
  have atFalse := congrArg (fun law => law ((), false)) (h false true trivial)
  simp [secretLaw, PMF.pure_apply] at atFalse

def sample (secret : Bool) (seed : Fin 2) : Bool := secret && decide (seed = 1)
def law (secret : Bool) : PMF Bool := Sampling.law (sample secret)
def oneWay (x y : Bool) : Prop := x = false ∧ y = true

theorem directed_privacy : Dovetail.Privacy.DirectedPrivacy (Real.log 2) 0 oneWay law := by
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  rintro x y ⟨rfl, rfl⟩ event
  have atoms (output : Bool) : law false output ≤ 2 * law true output := by
    apply Sampling.likelihood_of_counts
    cases output <;> decide +kernel
  have h := Sampling.event_bound atoms event
  simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h

theorem not_symmetric : ¬ Symmetric oneWay := by
  intro h
  have impossible := h (show oneWay false true from ⟨rfl, rfl⟩)
  simpa [oneWay] using impossible

/-- The missing reverse inequality actually fails on the event {true}. -/
theorem reverse_inequality_fails :
    ¬ (law true).toOuterMeasure {true} ≤
      ENNReal.ofReal (Real.exp (Real.log 2)) * (law false).toOuterMeasure {true} := by
  have yes : Sampling.count (sample true) true = 1 := by decide +kernel
  have no : Sampling.count (sample false) true = 0 := by decide +kernel
  simp [law, PMF.toOuterMeasure_apply_singleton, Sampling.law_apply, yes, no]

/-- Named symmetric replacement adjacency has a concrete pair of databases. -/
def bitNeighbors : Dovetail.Privacy.Adjacency (Fin 1 → Bool) :=
  Dovetail.Privacy.Adjacency.replacement ⟨fun _ => false, fun _ => true, 0,
    Bool.false_ne_true, by intro j different; exact False.elim (different (Subsingleton.elim _ _))⟩
end Dovetail.Examples.AuditExtensions.Privacy
