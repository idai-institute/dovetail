import Dovetail.KernelArena
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Dovetail.Probability
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

section Infinite
variable {H : Type} [Countable H]
local instance : MeasurableSpace H := ⊤

/-- Unconditional projective consistency, including the random initial history. -/
theorem infinite_prefix (initial : PMF H) (next : H → PMF H) (t : ℕ) :
    (infiniteLaw initial next).map (frestrictLe t) =
      Kernel.partialTraj (X := fun _ => H) (historyKernel next) 0 t ∘ₘ
        (initial.map (fun h => fun _ : Finset.Iic 0 => h)).toMeasure := by
  rw [infiniteLaw, Measure.map_comp _ _ (measurable_frestrictLe t), Kernel.traj_map_frestrictLe]

/-- Iterating a discrete kernel agrees with iterating normalized PMF bind. -/
def finiteLaw (initial : PMF H) (next : H → PMF H) : ℕ → PMF H
  | 0 => initial
  | t + 1 => (finiteLaw initial next t).bind next

def finiteMeasure (initial : PMF H) (next : H → PMF H) : ℕ → Measure H
  | 0 => initial.toMeasure
  | t + 1 => MeasureSemantics.discreteKernel next ∘ₘ finiteMeasure initial next t

theorem finite_backend_agreement (initial : PMF H) (next : H → PMF H) (t : ℕ) :
    finiteMeasure initial next t = (finiteLaw initial next t).toMeasure := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [finiteMeasure, ih, MeasureSemantics.discrete_comp, finiteLaw]

def lastPrefix (t : ℕ) (h : Finset.Iic t → H) : H :=
  h ⟨t, Finset.mem_Iic.mpr le_rfl⟩

theorem lastPrefix_measurable (t : ℕ) : Measurable (lastPrefix (H := H) t) :=
  measurable_pi_apply _

theorem partial_last_step (next : H → PMF H) (t : ℕ) :
    (Kernel.partialTraj (X := fun _ => H) (historyKernel next) t (t + 1)).map
      (lastPrefix (t + 1)) = historyKernel next t := by
  let e := MeasurableEquiv.piSingleton (X := fun _ => H) t
  have he : lastPrefix (H := H) (t + 1) ∘ IicProdIoc (X := fun _ => H) t (t + 1) =
      e.symm ∘ Prod.snd := by
    funext x
    simp [lastPrefix, IicProdIoc, e, MeasurableEquiv.piSingleton]
  rw [Kernel.partialTraj_succ_self,
    ← Kernel.map_comp_right _
      (f := IicProdIoc (X := fun _ => H) t (t + 1)) measurable_IicProdIoc
      (g := lastPrefix (H := H) (t + 1)) (lastPrefix_measurable (t + 1)), he,
    Kernel.map_comp_right _ measurable_snd e.symm.measurable,
    ← Kernel.snd_eq, Kernel.snd_prod,
    ← Kernel.map_comp_right _ e.measurable e.symm.measurable]
  have hid : e.symm ∘ e = id := funext (fun x => e.symm_apply_apply x)
  rw [hid, Kernel.map_id]

theorem historyKernel_eq_comap (next : H → PMF H) (t : ℕ) :
    historyKernel next t = (MeasureSemantics.discreteKernel next).comap
      (lastPrefix t) (lastPrefix_measurable t) := rfl

theorem prefix_last (initial : PMF H) (next : H → PMF H) (t : ℕ) :
    (Kernel.partialTraj (X := fun _ => H) (historyKernel next) 0 t ∘ₘ
      (initial.map (fun h => fun _ : Finset.Iic 0 => h)).toMeasure).map (lastPrefix t) =
      (finiteLaw initial next t).toMeasure := by
  induction t with
  | zero =>
    rw [Kernel.partialTraj_self, Measure.id_comp]
    rw [PMF.toMeasure_map (lastPrefix 0) (initial.map _) (lastPrefix_measurable 0), PMF.map_comp]
    change (initial.map id).toMeasure = initial.toMeasure
    rw [PMF.map_id]
  | succ t ih =>
    rw [Measure.map_comp _ _ (lastPrefix_measurable (t + 1)),
      Kernel.partialTraj_succ_eq_comp (Nat.zero_le t), Kernel.map_comp, partial_last_step,
      historyKernel_eq_comap, ← Kernel.comp_map _ _ (lastPrefix_measurable t),
      ← Measure.comp_assoc, ← Measure.map_comp _ _ (lastPrefix_measurable t), ih,
      MeasureSemantics.discrete_comp, finiteLaw]

/-- The original missing bridge: every time marginal of the constructed infinite
    execution is exactly the independently defined finite PMF execution law. -/
theorem infinite_marginal (initial : PMF H) (next : H → PMF H) (t : ℕ) :
    (infiniteLaw initial next).map (fun path => path t) = (finiteLaw initial next t).toMeasure := by
  have hm : Measurable (lastPrefix (H := H) t) := lastPrefix_measurable t
  have he : (fun path : ℕ → H => path t) = lastPrefix t ∘ frestrictLe t := rfl
  rw [he, ← Measure.map_map hm (measurable_frestrictLe t), infinite_prefix, prefix_last]


/-- Geometric bounds on finite marginals imply measure-zero perpetual failure in
    the actual infinite execution law. No enumeration of infinite paths is involved. -/
theorem perpetual_failure_zero (initial : PMF H) (next : H → PMF H) (bad : Set H)
    (measurableBad : MeasurableSet bad) (r : ℝ≥0∞) (hr : r < 1)
    (tails : ∀ t, (finiteLaw initial next t).toMeasure bad ≤ r ^ t) :
    infiniteLaw initial next {path | ∀ t, path t ∈ bad} = 0 := by
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
  intro t
  calc
    infiniteLaw initial next {path | ∀ t, path t ∈ bad} ≤
        infiniteLaw initial next ((fun path => path t) ⁻¹' bad) :=
      measure_mono (fun path h => h t)
    _ = (finiteLaw initial next t).toMeasure bad := by
      rw [← Measure.map_apply (measurable_pi_apply t) measurableBad, infinite_marginal]
    _ ≤ r ^ t := tails t

end Infinite

/-- Reuses the original Arena semantics without re-encoding player strategies. -/
theorem finiteLaw_arena {n : ℕ} (A : Arena n) (θ : A.Types) (σ : A.Profile)
    (η : A.Environment) (t : ℕ) :
    finiteLaw (A.run θ σ η 0) (A.next θ σ η) t = A.run θ σ η t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [finiteLaw, ih]; rfl

section ArenaInfinite
variable {n : ℕ} (A : Arena n) [Countable A.Hist]
local instance : MeasurableSpace A.Hist := ⊤

theorem infiniteRun_marginal (θ : A.Types) (σ : A.Profile) (η : A.Environment) (t : ℕ) :
    (infiniteRun A θ σ η).map (fun path => path t) = (A.run θ σ η t).toMeasure := by
  rw [infiniteRun, infinite_marginal, finiteLaw_arena]
end ArenaInfinite
end Dovetail.Probability
