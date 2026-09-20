import Dovetail.Properties.Privacy
import Dovetail.InfiniteBridge
import Mathlib.MeasureTheory.Constructions.Projective
import Dovetail.Controllers

noncomputable section
namespace Dovetail.Properties
variable {S T View : Type}

/-- A local joint transition with actual left/right marginals and relation preservation. -/
structure CoupledStep (left : S → PMF S) (right : T → PMF T) (R : S → T → Prop) where
  joint : S × T → PMF (S × T)
  left_marginal : ∀ z, (joint z).map Prod.fst = left z.1
  right_marginal : ∀ z, (joint z).map Prod.snd = right z.2
  preserves : ∀ z, R z.1 z.2 → ∀ z' ∈ (joint z).support, R z'.1 z'.2

def Coupling.step {p : PMF S} {q : PMF T} {R : S → T → Prop}
    (c : Coupling p q R) {left : S → PMF S} {right : T → PMF T}
    (K : CoupledStep left right R) : Coupling (p.bind left) (q.bind right) R where
  joint := c.joint.bind K.joint
  left := by
    rw [PMF.map_bind]
    simp_rw [K.left_marginal]
    change c.joint.bind (left ∘ Prod.fst) = _
    rw [← PMF.bind_map, c.left]
  right := by
    rw [PMF.map_bind]
    simp_rw [K.right_marginal]
    change c.joint.bind (right ∘ Prod.snd) = _
    rw [← PMF.bind_map, c.right]
  related := by
    intro z hz
    obtain ⟨w, hw, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact K.preserves w (c.related w hw) z hz

def Coupling.iterate {p : PMF S} {q : PMF T} {R : S → T → Prop}
    (c : Coupling p q R) {left : S → PMF S} {right : T → PMF T}
    (K : CoupledStep left right R) : (t : ℕ) →
    Coupling (Probability.finiteLaw p left t) (Probability.finiteLaw q right t) R
  | 0 => c
  | t + 1 => (c.iterate K t).step K

/-- Apply with history states and complete observation prefixes. Attacker memory and
    adaptive actions are part of the coupled transition, not omitted from this rule. -/
theorem execution_privacy {p : PMF S} {q : PMF T} {R : S → T → Prop}
    (initial : Coupling p q R) {left : S → PMF S} {right : T → PMF T}
    (step : CoupledStep left right R) (observeLeft : S → View) (observeRight : T → View)
    (observations : ∀ s t, R s t → observeLeft s = observeRight t) (time : ℕ) :
    (Probability.finiteLaw p left time).map observeLeft =
    (Probability.finiteLaw q right time).map observeRight :=
  privacy_of_coupling (initial.iterate step time) observeLeft observeRight observations
/-- The iterative rule applied to the actual active-coalition execution law. -/
theorem coalition_execution_privacy {n : ℕ} (A : Arena n) {C : Set (Fin n)} {Memory : Type}
    (θ θ' : A.Types) (honest : A.Profile) (η : A.Environment)
    (τ : A.CoalitionPolicy C Memory) (active : A.Hist → Bool)
    (idle : (i : C) → A.Action i.val)
    (R : A.CoalitionWorld Memory → A.CoalitionWorld Memory → Prop)
    (initial : Coupling (A.coalitionInitial θ τ) (A.coalitionInitial θ' τ) R)
    (step : CoupledStep (A.coalitionNext θ honest η τ active idle)
      (A.coalitionNext θ' honest η τ active idle) R)
    (views : ∀ s t, R s t → A.coalitionView (C := C) θ s = A.coalitionView (C := C) θ' t)
    (time : ℕ) :
    (A.runCoalition θ honest η τ active idle time).map (A.coalitionView (C := C) θ) =
    (A.runCoalition θ' honest η τ active idle time).map (A.coalitionView (C := C) θ') := by
  have runs : ∀ types time, A.runCoalition types honest η τ active idle time =
      Probability.finiteLaw (A.coalitionInitial types τ)
        (A.coalitionNext types honest η τ active idle) time := by
    intro types time
    induction time with
    | zero => rfl
    | succ t ih => simp only [Arena.runCoalition, Probability.finiteLaw, ih]
  rw [runs, runs]
  exact execution_privacy initial step _ _ views time

end Dovetail.Properties

namespace Dovetail.Probability
open MeasureTheory Preorder

/-- Equality of complete finite observable prefixes determines the infinite law.
    Equality of single-time observations alone would not be sufficient. -/
theorem path_law_of_prefixes {View : Type} [MeasurableSpace View]
    (μ ν : Measure (ℕ → View)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (prefixes : ∀ t, μ.map (frestrictLe t) = ν.map (frestrictLe t)) : μ = ν := by
  classical
  apply IsProjectiveLimit.unique (P := fun I : Finset ℕ => ν.map I.restrict)
  · intro I
    let last := I.sup id
    let select : (Finset.Iic last → View) → (I → View) :=
      fun f i => f ⟨i.val, Finset.mem_Iic.mpr (Finset.le_sup (f := id) i.property)⟩
    have measurableSelect : Measurable select := by
      apply measurable_pi_lambda
      intro i
      exact measurable_pi_apply _
    have factor : (I.restrict : (ℕ → View) → (I → View)) = select ∘ frestrictLe last := rfl
    rw [factor, ← Measure.map_map measurableSelect (measurable_frestrictLe last),
      prefixes last, Measure.map_map measurableSelect (measurable_frestrictLe last)]
    exact congrArg (fun f => ν.map f) factor.symm
  · intro I; rfl
end Dovetail.Probability
