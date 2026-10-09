import Dovetail.OperationalContext

/-! # Audit (property 11): Nash notions are fine; the inputs decide what they mean

**Review status: not checked by Angelo.**

`StrategicGame.Nash` and `EpsilonNash` are the standard definitions. Two inputs
decide what a claim built on them means.

* **`FullImplementation equilibrium good`** takes `equilibrium` as an arbitrary
  predicate, not `Nash`. In a coordination game with a good equilibrium (both A)
  and a bad one (both B), `not_fully_implemented` holds for the real solution
  concept, yet `rigged_full_implementation` holds once the "equilibrium" predicate
  already includes `good`.
* **`OperationalContext.RobustNash`** evaluates payoffs at the context's fixed
  `horizon`. `robustNash_horizon_zero`: with horizon 0 every profile, however bad,
  is 0-Nash, because no action has happened yet. More generally a deviation whose
  effect appears only after the horizon is never seen. -/

namespace DovetailAudit.Nash
open Dovetail

/-! ## `FullImplementation` trusts its `equilibrium` argument -/

/-- Both choose A (`true`): 2 each. Both choose B: 1 each. Mismatch: 0. -/
def coordination : StrategicGame (Fin 2) where
  Strategy _ := Bool
  payoff σ _ := if σ 0 = σ 1 then (if σ 0 then 2 else 1) else 0

def allA : coordination.Profile := fun _ => true
def allB : coordination.Profile := fun _ => false
def good (σ : coordination.Profile) : Prop := σ = allA

theorem allB_nash : coordination.Nash allB := by
  intro i τ
  fin_cases i <;> cases τ <;>
    simp [coordination, StrategicGame.change, Function.update, allB]

theorem allA_nash : coordination.Nash allA := by
  intro i τ
  fin_cases i <;> cases τ <;>
    simp [coordination, StrategicGame.change, Function.update, allA]

theorem allB_not_good : ¬ good allB := by
  intro h
  have := congrFun h 0
  simp [allA, allB] at this

/-- With the real solution concept, the bad equilibrium is caught. -/
theorem not_fully_implemented : ¬ coordination.FullImplementation coordination.Nash good :=
  fun h => allB_not_good (h.2 allB allB_nash)

/-- With `good` folded into the "equilibrium" predicate, the claim holds. -/
theorem rigged_full_implementation :
    coordination.FullImplementation (fun σ => coordination.Nash σ ∧ good σ) good :=
  ⟨⟨allA, allA_nash, rfl⟩, fun _ h => h.2⟩

/-! ## `RobustNash` only sees up to the horizon -/

/-- At horizon 0 the run is just the initial state, whatever anyone plays. -/
theorem robustNash_horizon_zero {n : ℕ} {A : Arena n} (C : OperationalContext A)
    (h0 : C.horizon = 0) (honest : A.Profile) : C.RobustNash honest 0 := by
  obtain ⟨prior, environments, nonempty, horizon, utility, outside, integrable⟩ := C
  subst h0
  intro θ η hη
  refine ⟨le_rfl, fun i τ => ?_⟩
  have same :
      (OperationalContext.game ⟨prior, environments, nonempty, 0, utility, outside, integrable⟩
        θ η hη).payoff
        ((OperationalContext.game ⟨prior, environments, nonempty, 0, utility, outside, integrable⟩
          θ η hη).change honest i τ) i =
      (OperationalContext.game ⟨prior, environments, nonempty, 0, utility, outside, integrable⟩
        θ η hη).payoff honest i := rfl
  rw [same, add_zero]

end DovetailAudit.Nash

#print axioms DovetailAudit.Nash.not_fully_implemented
#print axioms DovetailAudit.Nash.rigged_full_implementation
#print axioms DovetailAudit.Nash.robustNash_horizon_zero
