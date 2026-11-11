import Dovetail.Consensus.Bitcoin.MiningRace
import Dovetail.InfiniteEvents

/-! The actual infinite hitting event for the isolated IID race. The model is
still fixed difficulty with a known deficit; this does not assert a Bitcoin
network common-prefix or merchant-observation theorem. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.MiningRace
open MeasureTheory Dovetail.Probability
open scoped ENNReal

local instance : MeasurableSpace ℕ := ⊤

def step (q : ℝ≥0∞) (hq : q ≤ 1) (z : ℕ) : PMF ℕ :=
  (MiningRace.coin q hq).map (advance z)

theorem run_bind_step (q : ℝ≥0∞) (hq : q ≤ 1) (t z : ℕ) :
    (run q hq t z).bind (step q hq) = run q hq (t + 1) z := by
  induction t generalizing z with
  | zero => simp [run, step, PMF.map, Function.comp_def]
  | succ t ih => simp only [run, PMF.bind_bind]; congr 1; funext b; exact ih _

theorem finiteLaw_run (q : ℝ≥0∞) (hq : q ≤ 1) (z t : ℕ) :
    finiteLaw (PMF.pure z) (step q hq) t = run q hq t z := by
  induction t with
  | zero => rfl
  | succ t ih => rw [finiteLaw, ih, run_bind_step]

def infiniteRace (q : ℝ≥0∞) (hq : q ≤ 1) (z : ℕ) : Measure (ℕ → ℕ) :=
  infiniteLaw (PMF.pure z) (step q hq)

def everCatchup : Set (ℕ → ℕ) := {path | ∃ t, path t = 0}

theorem everCatchup_measurable : MeasurableSet everCatchup := by
  have event : everCatchup = ⋃ t : ℕ, {path : ℕ → ℕ | path t = 0} := by
    ext path; simp [everCatchup]
  rw [event]
  exact MeasurableSet.iUnion fun t => (measurable_pi_apply t) (measurableSet_singleton 0)

theorem zero_stable (q : ℝ≥0∞) (hq : q ≤ 1) (x : ℕ) (hx : x = 0)
    (y : ℕ) (hy : y ∈ (step q hq x).support) : y = 0 := by
  subst x
  obtain ⟨b, _, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  simpa [advance] using hb.symm

/-- The original PMF is exactly the endpoint law of this infinite process. -/
theorem infiniteRace_marginal (q : ℝ≥0∞) (hq : q ≤ 1) (z t : ℕ) :
    (infiniteRace q hq z).map (fun path => path t) = (run q hq t z).toMeasure := by
  rw [infiniteRace, infinite_marginal, finiteLaw_run]

theorem infiniteRace_hitWithin (q : ℝ≥0∞) (hq : q ≤ 1) (z t : ℕ) :
    infiniteRace q hq z {path | ∃ i ≤ t, path i = 0} = run q hq t z 0 := by
  rw [infiniteRace, infinite_hitWithin _ _ _ (zero_stable q hq), finiteLaw_run]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)

/-- No finite cutoff: this is a bound on the measurable event that the infinite
execution ever reaches deficit zero. All stochastic hypotheses remain in the
explicit law; none of them states the probability bound. -/
theorem ever_catchup_bound (q : ℝ≥0∞) (hq : q ≤ 1) (minority : q.toReal < 1 / 2) (z : ℕ) :
    infiniteRace q hq z everCatchup ≤ ENNReal.ofReal ((q.toReal / (1 - q.toReal)) ^ z) := by
  apply infinite_ever_bound (PMF.pure z) (step q hq) (· = 0) (zero_stable q hq)
  intro t
  rw [finiteLaw_run]
  change (run q hq t z).toMeasure {0} ≤ _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (pow_nonneg (div_nonneg ENNReal.toReal_nonneg (by linarith)) _)).mpr
    (catchup_bound q hq minority t z)

theorem ever_catchup_lower_bound (q : ℝ≥0∞) (hq : q ≤ 1) (z : ℕ) :
    ENNReal.ofReal (q.toReal ^ z) ≤ infiniteRace q hq z everCatchup := by
  calc
    _ ≤ run q hq z z 0 := by
      exact ENNReal.ofReal_le_of_le_toReal (all_attacker_lower_bound q hq z)
    _ = infiniteRace q hq z {path | ∃ i ≤ z, path i = 0} := (infiniteRace_hitWithin q hq z z).symm
    _ ≤ _ := measure_mono (fun (path : ℕ → ℕ) (h : ∃ i ≤ z, path i = 0) =>
      show path ∈ everCatchup from ⟨h.choose, h.choose_spec.2⟩)

end Dovetail.Consensus.Bitcoin.MiningRace
