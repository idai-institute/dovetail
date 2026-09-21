import Dovetail.InfiniteBridge

/-! Finite-prefix PMF semantics for events in actual infinite executions. -/
noncomputable section
namespace Dovetail.Probability
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

variable {H : Type} [Countable H]
local instance : MeasurableSpace H := ⊤

abbrev Prefix (H : Type) (t : ℕ) := Finset.Iic t → H

def extendPrefix (t : ℕ) (hs : Prefix H t) (x : H) : Prefix H (t + 1) :=
  IicProdIoc (X := fun _ => H) t (t + 1) (hs, MeasurableEquiv.piSingleton (X := fun _ => H) t x)

def prefixLaw (initial : PMF H) (next : H → PMF H) : (t : ℕ) → PMF (Prefix H t)
  | 0 => initial.map (fun x => fun _ => x)
  | t + 1 => (prefixLaw initial next t).bind fun hs =>
      (next (lastPrefix t hs)).map (extendPrefix t hs)

theorem partial_step_discrete (next : H → PMF H) (t : ℕ) :
    Kernel.partialTraj (X := fun _ => H) (historyKernel next) t (t + 1) =
      MeasureSemantics.discreteKernel (fun hs => (next (lastPrefix t hs)).map (extendPrefix t hs)) := by
  ext hs : 1
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply (f := IicProdIoc (X := fun _ => H) t (t + 1)) _ measurable_IicProdIoc hs,
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Kernel.map_apply (f := MeasurableEquiv.piSingleton (X := fun _ => H) t) _ (MeasurableEquiv.piSingleton (X := fun _ => H) t).measurable hs,
    Measure.map_map (g := Prod.mk hs) measurable_prodMk_left (MeasurableEquiv.piSingleton (X := fun _ => H) t).measurable,
    Measure.map_map (g := IicProdIoc (X := fun _ => H) t (t + 1)) measurable_IicProdIoc (by fun_prop)]
  exact (PMF.toMeasure_map (extendPrefix t hs) (next (lastPrefix t hs))
    (measurable_of_countable _))

theorem prefix_backend_agreement (initial : PMF H) (next : H → PMF H) (t : ℕ) :
    Kernel.partialTraj (X := fun _ => H) (historyKernel next) 0 t ∘ₘ
      (initial.map (fun h => fun _ : Finset.Iic 0 => h)).toMeasure =
        (prefixLaw initial next t).toMeasure := by
  induction t with
  | zero => simp [Kernel.partialTraj_self, prefixLaw]
  | succ t ih =>
      rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le t), ← Measure.comp_assoc,
        ih, partial_step_discrete, MeasureSemantics.discrete_comp]
      rfl

theorem infinite_prefixLaw (initial : PMF H) (next : H → PMF H) (t : ℕ) :
    (infiniteLaw initial next).map (frestrictLe t) = (prefixLaw initial next t).toMeasure := by
  rw [infinite_prefix, prefix_backend_agreement]

@[simp] theorem last_extendPrefix (t : ℕ) (hs : Prefix H t) (x : H) :
    lastPrefix (t + 1) (extendPrefix t hs x) = x := by
  simp [lastPrefix, extendPrefix, IicProdIoc_def, MeasurableEquiv.piSingleton]

theorem extendPrefix_before (t : ℕ) (hs : Prefix H t) (x : H) (i : Finset.Iic (t + 1))
    (hi : i.val ≤ t) : extendPrefix t hs x i = hs ⟨i.val, Finset.mem_Iic.mpr hi⟩ := by
  simp [extendPrefix, IicProdIoc_def, hi]

theorem prefix_lastLaw (initial : PMF H) (next : H → PMF H) (t : ℕ) :
    (prefixLaw initial next t).map (lastPrefix t) = finiteLaw initial next t := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (lastPrefix_measurable t), ← prefix_backend_agreement, prefix_last]

/-- Once an absorbing predicate holds anywhere in a supported prefix, it holds
at its last state. This is proved from the transition support, not assumed as a
property of infinite paths. -/
theorem prefix_absorbing (initial : PMF H) (next : H → PMF H) (P : H → Prop)
    (stable : ∀ x, P x → ∀ y ∈ (next x).support, P y) (t : ℕ)
    (hs : Prefix H t) (hh : hs ∈ (prefixLaw initial next t).support)
    (i : Finset.Iic t) (hp : P (hs i)) : P (lastPrefix t hs) := by
  induction t with
  | zero =>
      have he : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by
        apply Subtype.ext
        change i.val = 0
        have hi := Finset.mem_Iic.mp i.property
        omega
      simpa [he, lastPrefix] using hp
  | succ t ih =>
      obtain ⟨prev, hprev, hext⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hext
      rw [last_extendPrefix]
      by_cases hi : i.val ≤ t
      · rw [extendPrefix_before t prev x i hi] at hp
        exact stable _ (ih prev hprev ⟨i.val, Finset.mem_Iic.mpr hi⟩ hp) x hx
      · have he : i = ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩ := by
          apply Subtype.ext
          change i.val = t + 1
          have hi' := Finset.mem_Iic.mp i.property
          omega
        simpa [he, extendPrefix, IicProdIoc_def, MeasurableEquiv.piSingleton] using hp

/-- The probability of hitting an absorbing predicate by time t is exactly
its finite endpoint probability, now interpreted in the infinite execution. -/
theorem infinite_hitWithin (initial : PMF H) (next : H → PMF H) (P : H → Prop)
    (stable : ∀ x, P x → ∀ y ∈ (next x).support, P y) (t : ℕ) :
    infiniteLaw initial next {path | ∃ i ≤ t, P (path i)} =
      (finiteLaw initial next t).toMeasure {x | P x} := by
  have event : {path : ℕ → H | ∃ i ≤ t, P (path i)} =
      (frestrictLe t) ⁻¹' {hs : Prefix H t | ∃ i, P (hs i)} := by
    ext path
    constructor
    · rintro ⟨i, hi, hp⟩; exact ⟨⟨i, Finset.mem_Iic.mpr hi⟩, hp⟩
    · rintro ⟨i, hp⟩; exact ⟨i.val, Finset.mem_Iic.mp i.property, hp⟩
  rw [event, ← Measure.map_apply (measurable_frestrictLe t) (Set.to_countable _).measurableSet,
    infinite_prefixLaw]
  calc
    _ = (prefixLaw initial next t).toMeasure ((lastPrefix t) ⁻¹' {x | P x}) := by
      apply PMF.toMeasure_apply_eq_of_inter_support_eq _
        (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
      ext hs
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · rintro ⟨⟨i, hp⟩, hh⟩
        exact ⟨prefix_absorbing initial next P stable t hs hh i hp, hh⟩
      · rintro ⟨hp, hh⟩
        exact ⟨⟨⟨t, Finset.mem_Iic.mpr le_rfl⟩, hp⟩, hh⟩
    _ = _ := by
      rw [← Measure.map_apply (lastPrefix_measurable t) (Set.to_countable _).measurableSet,
        PMF.toMeasure_map _ _ (lastPrefix_measurable t), prefix_lastLaw]

/-- Uniform finite-horizon bounds extend to the actual measurable eventuality
in the infinite path measure, by continuity from below. -/
theorem infinite_ever_bound (initial : PMF H) (next : H → PMF H) (P : H → Prop)
    (stable : ∀ x, P x → ∀ y ∈ (next x).support, P y) (bound : ℝ≥0∞)
    (finiteBound : ∀ t, (finiteLaw initial next t).toMeasure {x | P x} ≤ bound) :
    infiniteLaw initial next {path | ∃ t, P (path t)} ≤ bound := by
  have event : {path : ℕ → H | ∃ t, P (path t)} = ⋃ t : ℕ, {path | ∃ i ≤ t, P (path i)} := by
    ext path
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, hp⟩; exact ⟨t, t, le_rfl, hp⟩
    · rintro ⟨t, i, _, hp⟩; exact ⟨i, hp⟩
  rw [event, (show Monotone (fun t : ℕ => {path : ℕ → H | ∃ i ≤ t, P (path i)}) from
    fun _ _ h _ ⟨i, hi, hp⟩ => ⟨i, hi.trans h, hp⟩).directed_le.measure_iUnion]
  exact iSup_le fun t => (infinite_hitWithin initial next P stable t).trans_le (finiteBound t)

end Dovetail.Probability
