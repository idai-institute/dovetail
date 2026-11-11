import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An isolated, fixed-difficulty mining race. A draw is an IID block winner;
true means the adversarial coalition. Deficit zero is absorbing and counts a
tie as attacker success. This is deliberately NOT a network common-prefix
theorem, nor a conversion from a merchant's observed confirmations to deficit. -/
noncomputable section
namespace Dovetail.Consensus.Bitcoin.MiningRace
open scoped ENNReal

def advance (deficit : ℕ) (attacker : Bool) : ℕ :=
  if deficit = 0 then 0 else if attacker then deficit - 1 else deficit + 1

/-- One IID block winner: `true` (the attacker) with probability `q`. Mathlib's
Bernoulli law takes an `ℝ≥0` parameter; this keeps the race's `ℝ≥0∞` interface. -/
def coin (q : ℝ≥0∞) (hq : q ≤ 1) : PMF Bool :=
  PMF.bernoulli q.toNNReal (by
    have h := ENNReal.toNNReal_mono ENNReal.one_ne_top hq
    rwa [ENNReal.toNNReal_one] at h)

theorem coin_apply (q : ℝ≥0∞) (hq : q ≤ 1) (b : Bool) :
    coin q hq b = bif b then q else 1 - q := by
  have hf : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  rw [coin, PMF.bernoulli_apply]
  cases b <;> simp [ENNReal.coe_sub, ENNReal.coe_toNNReal hf]

/-- An actual normalized law, recursively sampling fresh independent winners.
The horizon counts additional discoveries, not wall-clock seconds. -/
def run (q : ℝ≥0∞) (hq : q ≤ 1) : ℕ → ℕ → PMF ℕ
  | 0, z => PMF.pure z
  | t + 1, z => (coin q hq).bind (fun b => run q hq t (advance z b))

theorem run_zero (q : ℝ≥0∞) (hq : q ≤ 1) (t : ℕ) : run q hq t 0 = PMF.pure 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, advance, ih]

def probability (q : ℝ≥0∞) (hq : q ≤ 1) (t z : ℕ) : ℝ := (run q hq t z 0).toReal

theorem recurrence (q : ℝ≥0∞) (hq : q ≤ 1) (t z : ℕ) :
    probability q hq (t + 1) (z + 1) =
      q.toReal * probability q hq t z + (1 - q.toReal) * probability q hq t (z + 2) := by
  have hf : q ≠ ⊤ := ne_top_of_le_ne_top (by simp) hq
  have hsub : (1 - q).toReal = 1 - q.toReal := by
    rw [ENNReal.toReal_sub_of_le hq (by simp)]; simp
  unfold probability
  simp only [run, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, coin_apply,
    Bool.cond_true, Bool.cond_false, advance, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, ↓reduceIte, Nat.add_sub_cancel, Bool.false_eq_true,
    Nat.add_assoc]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hf (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (ne_top_of_le_ne_top (by simp) tsub_le_self) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul, hsub]

theorem probability_nonnegative (q : ℝ≥0∞) (hq : q ≤ 1) (t z : ℕ) :
    0 ≤ probability q hq t z := ENNReal.toReal_nonneg

theorem harmonic {a : ℝ} (_ha : 0 ≤ a) (hb : a < 1 / 2) (z : ℕ) :
    a * (a / (1 - a)) ^ z + (1 - a) * (a / (1 - a)) ^ (z + 2) =
      (a / (1 - a)) ^ (z + 1) := by
  have hn : 1 - a ≠ 0 := by linarith
  rw [pow_add, pow_add]
  field_simp
  ring

/-- Uniform in every finite horizon, proved from the execution recurrence.
The adversary may aggregate any number of miners into its block share `q`. -/
theorem catchup_bound (q : ℝ≥0∞) (hq : q ≤ 1) (minority : q.toReal < 1 / 2)
    (t z : ℕ) : probability q hq t z ≤ (q.toReal / (1 - q.toReal)) ^ z := by
  have hnon : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  have hp : 0 ≤ 1 - q.toReal := by linarith
  induction t generalizing z with
  | zero =>
    by_cases hz : z = 0
    · subst z; simp [probability, run]
    · simp [probability, run, PMF.pure_apply, hz, Ne.symm hz, div_nonneg hnon hp]
  | succ t ih =>
    cases z with
    | zero => simp [probability, run_zero]
    | succ z =>
      rw [recurrence]
      calc
        _ ≤ q.toReal * (q.toReal / (1 - q.toReal)) ^ z +
            (1 - q.toReal) * (q.toReal / (1 - q.toReal)) ^ (z + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih z) hnon)
            (mul_le_mul_of_nonneg_left (ih (z + 2)) hp)
        _ = _ := harmonic hnon minority z

/-- A finite confirmation margin never makes catch-up impossible when q > 0:
the first `z` discoveries can all belong to the adversary. -/
theorem all_attacker_lower_bound (q : ℝ≥0∞) (hq : q ≤ 1) (z : ℕ) :
    q.toReal ^ z ≤ probability q hq z z := by
  have hnon : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  have hp : 0 ≤ 1 - q.toReal := by
    have := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hq
    simpa using sub_nonneg.mpr this
  induction z with
  | zero => simp [probability, run]
  | succ z ih =>
    rw [recurrence, pow_succ]
    have hx := probability_nonnegative q hq z (z + 2)
    nlinarith [mul_le_mul_of_nonneg_left ih hnon, mul_nonneg hp hx]

theorem finite_margin_risk (q : ℝ≥0∞) (hq : q ≤ 1) (positive : 0 < q.toReal) (z : ℕ) :
    0 < probability q hq z z := lt_of_lt_of_le (pow_pos positive _) (all_attacker_lower_bound q hq z)

end Dovetail.Consensus.Bitcoin.MiningRace
