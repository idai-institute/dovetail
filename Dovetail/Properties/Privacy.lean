import Dovetail.Core
import Dovetail.Temporal
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Dovetail.Properties
open scoped ENNReal
variable {Input Output S T View : Type}

def PerfectPrivacy (law : Input → PMF Output) (publicEquivalent : Input → Input → Prop) : Prop :=
  ∀ x y, publicEquivalent x y → law x = law y

/-- Event-based total-variation bound, valid on every set because PMFs are discrete.
    Both inequalities are included explicitly. -/
def StatisticalDistanceAtMost (δ : ℝ≥0∞) (p q : PMF Output) : Prop :=
  ∀ B : Set Output,
    p.toOuterMeasure B ≤ q.toOuterMeasure B + δ ∧
    q.toOuterMeasure B ≤ p.toOuterMeasure B + δ
def StatisticalPrivacy (δ : ℝ≥0∞) (law : Input → PMF Output)
    (publicEquivalent : Input → Input → Prop) : Prop :=
  ∀ x y, publicEquivalent x y → StatisticalDistanceAtMost δ (law x) (law y)
def DifferentialPrivacy (ε : ℝ) (δ : ℝ≥0∞) (adjacent : Input → Input → Prop)
    (law : Input → PMF Output) : Prop :=
  0 ≤ ε ∧ ∀ x y, adjacent x y → ∀ B : Set Output,
    (law x).toOuterMeasure B ≤ ENNReal.ofReal (Real.exp ε) * (law y).toOuterMeasure B + δ

def Negligible (advantage : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, |advantage n| ≤ 1 / ((n : ℝ) + 1) ^ c

/-- A semantic interface for computational privacy. `admissible` must come from
    a machine/cost model; extensional Lean functions do not by themselves define PPT. -/
def ComputationalIndistinguishable (Obs : ℕ → Type)
    (p q : (n : ℕ) → PMF (Obs n))
    (admissible : ((n : ℕ) → Obs n → PMF Bool) → Prop) : Prop :=
  ∀ D, admissible D → Negligible (fun n =>
    (((p n).bind (D n)) true).toReal - (((q n).bind (D n)) true).toReal)

/-- Possibility-based deniability: each actual transcript has a possible alternative
    with a different protected fact. This does not assert comparable probabilities. -/
def Deniability {Secret : Type} (runs : Set (Trace S)) (secret : Trace S → Secret)
    (observe : Trace S → View) : Prop :=
  ∀ ρ ∈ runs, ∃ ρ' ∈ runs, secret ρ' ≠ secret ρ ∧ observe ρ' = observe ρ
def DeniableAs {Secret : Type} (runs : Secret → Set (Trace S))
    (observe : Trace S → View) (allowed : Secret → Secret → Prop) : Prop :=
  ∀ x y, allowed x y → ∀ ρ ∈ runs x, ∃ ρ' ∈ runs y, observe ρ' = observe ρ

structure Coupling (p : PMF S) (q : PMF T) (R : S → T → Prop) where
  joint : PMF (S × T)
  left : joint.map Prod.fst = p
  right : joint.map Prod.snd = q
  related : ∀ z ∈ joint.support, R z.1 z.2

theorem map_eq_of_support (p : PMF S) (f g : S → View)
    (h : ∀ s ∈ p.support, f s = g s) : p.map f = p.map g := by
  classical
  ext v
  simp only [PMF.map_apply]
  apply tsum_congr
  intro s
  by_cases hs : p s = 0
  · simp [hs]
  · rw [h s ((PMF.mem_support_iff p s).mpr hs)]

/-- An observation-preserving coupling proves equality of observable distributions. -/
theorem privacy_of_coupling {p : PMF S} {q : PMF T} {R : S → T → Prop}
    (c : Coupling p q R) (leftView : S → View) (rightView : T → View)
    (hview : ∀ s t, R s t → leftView s = rightView t) :
    p.map leftView = q.map rightView := by
  have h : (c.joint.map Prod.fst).map leftView = (c.joint.map Prod.snd).map rightView := by
    rw [PMF.map_comp, PMF.map_comp]
    exact map_eq_of_support c.joint _ _ (fun z hz => hview _ _ (c.related z hz))
  simpa only [c.left, c.right] using h

theorem perfect_implies_statistical {law : Input → PMF Output}
    {publicEquivalent : Input → Input → Prop}
    (h : PerfectPrivacy law publicEquivalent) : StatisticalPrivacy 0 law publicEquivalent := by
  intro x y hxy B
  rw [h x y hxy]
  simp

end Dovetail.Properties
