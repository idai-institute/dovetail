import Dovetail.Continuous

noncomputable section
namespace Dovetail.MeasureSemantics
open MeasureTheory ProbabilityTheory Preorder
variable {S : Type} [MeasurableSpace S]

def finite (initial : Measure S) (next : Kernel S S) : ℕ → Measure S
  | 0 => initial
  | t + 1 => next ∘ₘ finite initial next t

def last (t : ℕ) (h : Finset.Iic t → S) : S := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩

theorem measurable_last (t : ℕ) : Measurable (last (S := S) t) := measurable_pi_apply _

theorem measurable_start : Measurable (fun s : S => fun _ : Finset.Iic 0 => s) :=
  measurable_pi_lambda _ (fun _ => measurable_id)

theorem partial_last_step (next : Kernel S S) [IsMarkovKernel next] (t : ℕ) :
    (Kernel.partialTraj (X := fun _ => S) (stepKernel next) t (t + 1)).map (last (t + 1)) =
      stepKernel next t := by
  let e := MeasurableEquiv.piSingleton (X := fun _ => S) t
  have he : last (S := S) (t + 1) ∘ IicProdIoc (X := fun _ => S) t (t + 1) =
      e.symm ∘ Prod.snd := by
    funext x
    simp [last, IicProdIoc, e, MeasurableEquiv.piSingleton]
  rw [Kernel.partialTraj_succ_self,
    ← Kernel.map_comp_right _ (f := IicProdIoc (X := fun _ => S) t (t + 1)) measurable_IicProdIoc (g := last (S := S) (t + 1)) (measurable_last (t + 1)), he,
    Kernel.map_comp_right _ measurable_snd e.symm.measurable,
    ← Kernel.snd_eq, Kernel.snd_prod,
    ← Kernel.map_comp_right _ e.measurable e.symm.measurable]
  have hid : e.symm ∘ e = id := funext (fun x => e.symm_apply_apply x)
  rw [hid, Kernel.map_id]

theorem prefix_last (initial : Measure S) (next : Kernel S S) [IsMarkovKernel next] (t : ℕ) :
    (Kernel.partialTraj (X := fun _ => S) (stepKernel next) 0 t ∘ₘ
      initial.map (fun s => fun _ : Finset.Iic 0 => s)).map (last t) = finite initial next t := by
  induction t with
  | zero =>
    rw [Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map (measurable_last 0) measurable_start]
    exact Measure.map_id
  | succ t ih =>
    rw [Measure.map_comp _ _ (measurable_last (t + 1)),
      Kernel.partialTraj_succ_eq_comp (Nat.zero_le t), Kernel.map_comp, partial_last_step]
    change (next.comap (last t) (measurable_last t) ∘ₖ _) ∘ₘ _ = _
    rw [← Kernel.comp_map _ _ (measurable_last t), ← Measure.comp_assoc,
      ← Measure.map_comp _ _ (measurable_last t), ih, finite]

/-- Every time marginal of the general infinite law is the actual finite iteration. -/
theorem infinite_marginal (initial : Measure S) (next : Kernel S S) [IsMarkovKernel next] (t : ℕ) :
    (infinite initial next).map (fun path => path t) = finite initial next t := by
  have he : (fun path : ℕ → S => path t) = last t ∘ frestrictLe t := rfl
  rw [he, ← Measure.map_map (measurable_last t) (measurable_frestrictLe t), infinite_prefix]
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map measurable_start, prefix_last]

theorem Plant.infinite_marginal {A : Type} [MeasurableSpace A] (P : Plant S A)
    (policy : Kernel S A) [IsMarkovKernel policy] (t : ℕ) :
    (P.infinite policy).map (fun path => path t) = P.run policy t := by
  rw [Plant.infinite, MeasureSemantics.infinite_marginal]
  induction t with
  | zero => rfl
  | succ t ih => rw [finite, ih]; rfl
end Dovetail.MeasureSemantics
