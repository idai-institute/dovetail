import Dovetail.BoundedUtility

/-! Expected utility of an execution whose only randomness is a finite tape.
If a law on histories is the image of a law on a finite type, the expectation of
any utility is a finite sum over that type. No bound on the utility is needed,
and the history type may be infinite. -/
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

theorem expectation_map_fintype {X H : Type} [Fintype X] (p : PMF X) (g : X → H) (u : H → ℝ)
    (integrable : Summable (fun h => ((p.map g) h).toReal * u h)) :
    expectation (p.map g) u integrable = ∑ x, (p x).toReal * u (g x) :=
  (map_fintype_hasSum p g u).tsum_eq

end Dovetail.Probability
