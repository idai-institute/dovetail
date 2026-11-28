import Dovetail.Examples.Congestion
import Dovetail.Mechanisms.Sealed
import Dovetail.Properties.Transactions

/-! Each red audit finding (properties 3, 7, 11 and 13) comes with the audit's own
counterexample. The repaired definition must reject it, and the old reading must
still accept it so the regression shows the difference. -/
noncomputable section
namespace Dovetail.Tests.RedAudit
open Properties Temporal
open scoped Classical

/-! ### 3. Termination means reaching `done` and never revoking it -/

/-- Done at time 0 only, then never again. -/
def blip : Trace Bool := fun t => decide (t = 0)

example : Liveness (· = true) blip := ⟨0, rfl⟩

example : ¬ Termination (· = true) blip := by
  intro h
  have := h.2 0 1 (Nat.zero_le 1) rfl
  simp [blip] at this

/-- A counter that steps to 3 and then has nothing left to do. -/
def capped : Trace ℕ := fun t => min t 3
def canStep (s : ℕ) (_ : Unit) : Prop := s < 3

example : Termination (Quiescent canStep) capped := by
  refine ⟨⟨3, fun _ => by simp [canStep, capped]⟩, fun t u le quiet a => ?_⟩
  have h3 : 3 ≤ t := by
    by_contra lt
    exact quiet () (by simp [canStep, capped]; omega)
  simp [canStep, capped]
  omega

/-! ### 7. A retry that aborts and then commits the same payment -/

/-- Payment 0 is aborted at time 1 and committed from time 2 on. -/
def retryCommitted (_ : Unit) (s : ℕ) : Prop := 2 ≤ s
def retryAborted (_ : Unit) (s : ℕ) : Prop := s = 1
def retryEffect (s : ℕ) (_ : Unit) (_ : Unit) : Prop := 2 ≤ s

example : ExclusiveAtEachInstant retryCommitted retryAborted id := by
  rintro t ⟨⟩ ⟨c, a⟩
  simp only [retryCommitted, retryAborted, id] at c a
  omega

example : ¬ ExclusiveResolution retryCommitted retryAborted id :=
  fun h => h 2 1 () ⟨le_rfl, rfl⟩

/-- Per-state atomicity still accepts the retry: effects match the decision at
every instant. -/
theorem retry_atomic :
    Atomicity (fun _ => Set.univ) retryEffect retryCommitted retryAborted id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t tx
    by_cases h : 2 ≤ t
    · exact Or.inl fun _ _ => h
    · exact Or.inr fun _ _ e => h e
  · exact fun _ _ _ _ e => e
  · exact fun _ _ c _ _ => c
  · intro t tx a
    simp only [retryAborted, id] at a
    subst a
    exact ⟨by simp [retryCommitted], fun _ _ e => by simp [retryEffect] at e⟩

example : ¬ DurableAtomicity (fun _ => Set.univ) retryEffect retryCommitted retryAborted id :=
  fun h => h.exclusive 2 1 () ⟨le_rfl, rfl⟩

/-- Committed with its effect at time 1, then both vanish at time 2. -/
def vanish (_ : Unit) (s : ℕ) : Prop := s = 1
def vanishEffect (s : ℕ) (_ : Unit) (_ : Unit) : Prop := s = 1

example : Atomicity (fun _ => Set.univ) vanishEffect vanish (fun _ _ => False) id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t tx
    by_cases h : t = 1
    · exact Or.inl fun _ _ => h
    · exact Or.inr fun _ _ e => h e
  · exact fun _ _ _ _ e => e
  · exact fun _ _ c _ _ => c
  · exact fun _ _ a => a.elim

example : ¬ DurableAtomicity (fun _ => Set.univ) vanishEffect vanish (fun _ _ => False) id := by
  intro h
  have := h.effects_persist () 1 2 (by decide) rfl () (Set.mem_univ _)
  simp [vanishEffect] at this

/-! ### 11. Full implementation with a rigged equilibrium predicate -/

open Examples.Congestion in
/-- Declares only the good profile an "equilibrium". -/
def rigged : Implementation.Specification (Outcome := ℕ) game.toReal :=
  { requirement with equilibrium := (· = goodEquilibrium) }

open Examples.Congestion in
example : rigged.Full :=
  ⟨⟨goodEquilibrium, rfl⟩, fun σ h => by
    subst h
    change socialCost goodEquilibrium ≤ 10
    decide⟩

open Examples.Congestion in
example : ¬ rigged.CoversNash := by
  intro covers
  have h : badEquilibrium = goodEquilibrium := covers _ (game.nash_toReal bad_nash)
  have := congrArg socialCost h
  rw [inefficient_equilibrium.1, inefficient_equilibrium.2] at this
  exact absurd this (by decide)

open Examples.Congestion in
example : requirement.CoversNash := fun _ h => h

/-! ### 13. Individual rationality against a literal zero -/

/-- Abstaining (`none`) pays 1, participating pays 0. -/
def paidAbstention : Mechanisms.Sealed 1 where
  Private := Unit
  Report := Unit
  Outcome := Option Unit
  settle reports := reports 0
  utility _ outcome _ := if outcome = none then 1 else 0
  recommend _ _ := .submit ()

example : paidAbstention.IndividuallyRational := by
  intro values i
  change (0 : ℚ) ≤ (if (some () : Option Unit) = none then 1 else 0)
  simp

example : ¬ paidAbstention.AbstentionRational := by
  intro h
  have bad := h (fun _ => ()) 0
  change (if (none : Option Unit) = none then (1 : ℚ) else 0) ≤
    (if (some () : Option Unit) = none then 1 else 0) at bad
  norm_num at bad

end Dovetail.Tests.RedAudit
