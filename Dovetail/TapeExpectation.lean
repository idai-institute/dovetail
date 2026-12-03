import Dovetail.BoundedUtility

/-! Expected utility of an execution whose only randomness is a finite tape.
If a law on histories is the image of a law on a finite type, the expectation of
any utility is a finite sum over that type. No bound on the utility is needed,
and the history type may be infinite.

A law that is a mixture over a finite type has, as its expectation, the weighted
sum of the expectations of its components. This covers an execution that starts
from a finite draw and continues under an arbitrary, possibly randomised,
strategy. -/
noncomputable section
namespace Dovetail.Probability
open scoped ENNReal

/-- The expectation of `u` under the image of a finite law is a finite sum. -/
theorem map_fintype_hasSum {X H : Type} [Fintype X] (p : PMF X) (g : X → H) (u : H → ℝ) :
    HasSum (fun h => ((p.map g) h).toReal * u h) (∑ x, (p x).toReal * u (g x)) := by
  have pointwise : ∀ h, ((p.map g) h).toReal * u h =
      ∑ x, (p x).toReal * (PMF.pure (g x) h).toReal * u h := by
    intro h
    have mass : (p.map g) h = ∑ x, p x * PMF.pure (g x) h := by
      show (p.bind (fun x => PMF.pure (g x))) h = ∑ x, p x * PMF.pure (g x) h
      rw [PMF.bind_apply, tsum_fintype] <;> rfl
    have finite : ∀ x ∈ (Finset.univ : Finset X), p x * PMF.pure (g x) h ≠ ∞ :=
      fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((PMF.pure (g x)).apply_ne_top h)
    rw [mass, ENNReal.toReal_sum finite, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [ENNReal.toReal_mul]
  have each : ∀ x ∈ (Finset.univ : Finset X),
      HasSum (fun h => (p x).toReal * (PMF.pure (g x) h).toReal * u h)
        ((p x).toReal * u (g x)) := by
    intro x _
    have single : HasSum (fun h => (p x).toReal * (PMF.pure (g x) h).toReal * u h)
        ((p x).toReal * (PMF.pure (g x) (g x)).toReal * u (g x)) :=
      hasSum_single (g x) (fun h hne => by
        show (p x).toReal * (PMF.pure (g x) h).toReal * u h = 0
        rw [PMF.pure_apply_of_ne (g x) h hne]
        simp)
    have value : (p x).toReal * (PMF.pure (g x) (g x)).toReal * u (g x) =
        (p x).toReal * u (g x) := by
      rw [PMF.pure_apply_self]
      simp
    rw [value] at single
    exact single
  have total : HasSum (fun h => ∑ x, (p x).toReal * (PMF.pure (g x) h).toReal * u h)
      (∑ x, (p x).toReal * u (g x)) := hasSum_sum each
  have same : (fun h => ((p.map g) h).toReal * u h) =
      fun h => ∑ x, (p x).toReal * (PMF.pure (g x) h).toReal * u h := funext pointwise
  rw [same]
  exact total

/-- For a law on a finite type pushed forward along any map, the expectation of an integrable
function is the finite sum, over the original outcomes, of each outcome's probability times the
function at its image. -/
theorem expectation_map_fintype {X H : Type} [Fintype X] (p : PMF X) (g : X → H) (u : H → ℝ)
    (integrable : Summable (fun h => ((p.map g) h).toReal * u h)) :
    expectation (p.map g) u integrable = ∑ x, (p x).toReal * u (g x) :=
  (map_fintype_hasSum p g u).tsum_eq

/-- The expectation of `u` under a mixture over a finite type is the weighted
sum of the expectations under its components. -/
theorem bind_fintype_hasSum {X H : Type} [Fintype X] (p : PMF X) (f : X → PMF H) (u : H → ℝ)
    (v : X → ℝ) (each : ∀ x, HasSum (fun h => ((f x) h).toReal * u h) (v x)) :
    HasSum (fun h => ((p.bind f) h).toReal * u h) (∑ x, (p x).toReal * v x) := by
  have pointwise : ∀ h, ((p.bind f) h).toReal * u h =
      ∑ x, (p x).toReal * (((f x) h).toReal * u h) := by
    intro h
    have mass : (p.bind f) h = ∑ x, p x * (f x) h := by
      rw [PMF.bind_apply, tsum_fintype] <;> rfl
    have finite : ∀ x ∈ (Finset.univ : Finset X), p x * (f x) h ≠ ∞ :=
      fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((f x).apply_ne_top h)
    rw [mass, ENNReal.toReal_sum finite, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [ENNReal.toReal_mul, mul_assoc]
  have parts : ∀ x ∈ (Finset.univ : Finset X),
      HasSum (fun h => (p x).toReal * (((f x) h).toReal * u h)) ((p x).toReal * v x) :=
    fun x _ => (each x).mul_left (p x).toReal
  have total : HasSum (fun h => ∑ x, (p x).toReal * (((f x) h).toReal * u h))
      (∑ x, (p x).toReal * v x) := hasSum_sum parts
  have same : (fun h => ((p.bind f) h).toReal * u h) =
      fun h => ∑ x, (p x).toReal * (((f x) h).toReal * u h) := funext pointwise
  rw [same]
  exact total

/-- A bound on the expectation under each component of a mixture over a finite
type bounds the expectation under the mixture. -/
theorem expectation_bind_fintype_le {X H : Type} [Fintype X] (p : PMF X) (f : X → PMF H)
    (u : H → ℝ) (w : X → ℝ)
    (integrable : Summable (fun h => ((p.bind f) h).toReal * u h))
    (each : ∀ x, Summable (fun h => ((f x) h).toReal * u h))
    (below : ∀ x, expectation (f x) u (each x) ≤ w x) :
    expectation (p.bind f) u integrable ≤ ∑ x, (p x).toReal * w x := by
  have value : expectation (p.bind f) u integrable =
      ∑ x, (p x).toReal * expectation (f x) u (each x) :=
    (bind_fintype_hasSum p f u (fun x => expectation (f x) u (each x))
      (fun x => (each x).hasSum)).tsum_eq
  rw [value]
  exact Finset.sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (below x) ENNReal.toReal_nonneg)

end Dovetail.Probability
