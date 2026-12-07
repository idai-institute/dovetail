import Dovetail.Consensus.CommitRevealBoundaries
import Dovetail.TapeExpectation

/-! The commit-and-reveal beacon when a withheld value restarts the round.

Under this rule the last revealer, seeing that the output would be `g`, may
withhold its value; the round is then run again with fresh values, and it
forfeits a deposit. At most a fixed number of restarts are possible. A fresh
round has a uniform output, since one honest value is uniform.

The last revealer's expected payoff is defined by the recursion this gives: with
no restart left it is the average of its value over a uniform output; with one
more, each output is either kept or exchanged, at the cost of the deposit, for
the expected payoff with one restart fewer.

* A restart is a fresh draw, not a chosen output. If the deposit is at least
  the amount by which the average value exceeds the value of any output,
  never restarting is best. For a prize on one outcome that is the prize
  divided by the size of the group, where leaving a withheld value out of the
  sum needs the whole prize.
* With a deposit below that and more than one possible output, restarting on a
  miss is strictly better.
* With no deposit, restarting on every miss reaches the target with
  probability `1 - (1 - 1/n) ^ (k + 1)` when `k` restarts are possible. That is
  below the doubling for one restart and tends to one.

The last of these is also proved for the law of the output itself, built by
composing uniform draws, and not only for the recursion.

Nothing here is an arena: the restart rule is analysed as a decision problem
for the last revealer alone, with the other participants' values uniform in
every round. -/
noncomputable section
namespace Dovetail.Consensus.CommitReveal
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The average of `u` over a uniform output. -/
def average (u : G → ℝ) : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ g, u g

/-- If one valuation is at most another at every output, its average over a uniform output is at
most the other's. -/
theorem average_mono {a b : G → ℝ} (below : ∀ g, a g ≤ b g) : average a ≤ average b :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => below g))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The average over a uniform output of a prize on one target is the prize divided by the number
of outputs. -/
theorem average_prize (V : ℝ) (t : G) : average (prize V t) = (Fintype.card G : ℝ)⁻¹ * V := by
  show (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (if g = t then V else 0) = (Fintype.card G : ℝ)⁻¹ * V
  rw [sum_single]

/-- The average of a function that is `V` at one output and `c` everywhere else. -/
theorem average_split (t : G) (c V : ℝ) :
    average (fun g => if g = t then V else c) = c + (Fintype.card G : ℝ)⁻¹ * (V - c) := by
  have pointwise : ∀ g : G, (if g = t then V else c) = c + (if g = t then V - c else 0) := by
    intro g
    by_cases same : g = t
    · rw [ite_eq_left same, ite_eq_left same]
      ring
    · rw [ite_eq_right same, ite_eq_right same, add_zero]
  have total : ∑ g : G, (if g = t then V else c) = (Fintype.card G : ℝ) * c + (V - c) := by
    rw [Finset.sum_congr rfl (fun g _ => pointwise g), Finset.sum_add_distrib, sum_single,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have positive : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have cancel : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * c) = c := by
    rw [← mul_assoc, inv_mul_cancel₀ positive, one_mul]
  show (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (if g = t then V else c) =
    c + (Fintype.card G : ℝ)⁻¹ * (V - c)
  rw [total, mul_add, cancel]

/-- The last revealer's expected payoff when a withheld value restarts the
round and at most `k` restarts remain. `again g` says whether it withholds on
seeing that the output would be `g`; each restart forfeits `D`. -/
def restartValue (u : G → ℝ) (D : ℝ) (again : G → Bool) : ℕ → ℝ
  | 0 => average u
  | k + 1 => average (fun g => bif again g then restartValue u D again k - D else u g)

/-- Never restarting is worth the average, however many restarts are possible. -/
theorem restart_never (u : G → ℝ) (D : ℝ) (k : ℕ) :
    restartValue u D (fun _ => false) k = average u := by
  cases k <;> rfl

/-- If the deposit is at least the amount by which the average value exceeds
the value of any output, no rule does better than never restarting. -/
theorem restart_reveal_best (u : G → ℝ) (D : ℝ) (covered : ∀ g, average u - u g ≤ D)
    (again : G → Bool) (k : ℕ) : restartValue u D again k ≤ average u := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    show average (fun g => bif again g then restartValue u D again k - D else u g) ≤ average u
    refine average_mono (fun g => ?_)
    show (bif again g then restartValue u D again k - D else u g) ≤ u g
    cases again g with
    | false => exact le_refl _
    | true =>
      show restartValue u D again k - D ≤ u g
      linarith [covered g]

/-- For a prize on one outcome, a deposit of the prize divided by the size of
the group is enough. -/
theorem prize_restart_covered {V D : ℝ} (nonneg : 0 ≤ V)
    (enough : (Fintype.card G : ℝ)⁻¹ * V ≤ D) (t g : G) :
    average (prize V t) - prize V t g ≤ D := by
  rw [average_prize]
  show (Fintype.card G : ℝ)⁻¹ * V - (if g = t then V else 0) ≤ D
  by_cases same : g = t
  · rw [ite_eq_left same]
    linarith
  · rw [ite_eq_right same]
    linarith

/-- Restart whenever the output would miss the target. -/
def retry (t : G) : G → Bool := fun g => decide (g ≠ t)

/-- One more possible restart, for a prize and the rule that restarts on a miss. -/
theorem retry_value_succ (V D : ℝ) (t : G) (k : ℕ) :
    restartValue (prize V t) D (retry t) (k + 1) =
      (restartValue (prize V t) D (retry t) k - D) +
        (Fintype.card G : ℝ)⁻¹ * (V - (restartValue (prize V t) D (retry t) k - D)) := by
  have pointwise :
      (fun g => bif retry t g then restartValue (prize V t) D (retry t) k - D else prize V t g) =
        (fun g => if g = t then V else restartValue (prize V t) D (retry t) k - D) := by
    funext g
    show (bif retry t g then restartValue (prize V t) D (retry t) k - D else prize V t g) =
      (if g = t then V else restartValue (prize V t) D (retry t) k - D)
    by_cases same : g = t
    · have decision : retry t g = false := decide_eq_false (fun apart => apart same)
      have kept : prize V t g = V := ite_eq_left same
      rw [decision, ite_eq_left same]
      exact kept
    · have decision : retry t g = true := decide_eq_true same
      rw [decision, ite_eq_right same] <;> rfl
  show average
      (fun g => bif retry t g then restartValue (prize V t) D (retry t) k - D else prize V t g) =
    (restartValue (prize V t) D (retry t) k - D) +
      (Fintype.card G : ℝ)⁻¹ * (V - (restartValue (prize V t) D (retry t) k - D))
  rw [pointwise, average_split]

/-- With a deposit below the prize divided by the size of the group, and more
than one possible output, restarting on a miss is strictly better than never
restarting. -/
theorem restart_pays (V D : ℝ) (t : G) (several : 1 < Fintype.card G)
    (cheap : D < (Fintype.card G : ℝ)⁻¹ * V) :
    restartValue (prize V t) D (fun _ => false) 1 < restartValue (prize V t) D (retry t) 1 := by
  have large : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast several
  have small : (Fintype.card G : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ large
  have gain := mul_pos (sub_pos.mpr cheap) (sub_pos.mpr small)
  have never : restartValue (prize V t) D (fun _ => false) 1 = (Fintype.card G : ℝ)⁻¹ * V :=
    (restart_never (prize V t) D 1).trans (average_prize V t)
  have first : restartValue (prize V t) D (retry t) 0 = (Fintype.card G : ℝ)⁻¹ * V :=
    average_prize V t
  have once : restartValue (prize V t) D (retry t) 1 =
      ((Fintype.card G : ℝ)⁻¹ * V - D) +
        (Fintype.card G : ℝ)⁻¹ * (V - ((Fintype.card G : ℝ)⁻¹ * V - D)) := by
    have step := retry_value_succ V D t 0
    rw [first] at step
    exact step
  rw [never, once]
  nlinarith [gain]

/-- With no deposit, one more possible restart multiplies the chance of missing
the target by `1 - 1/n`. -/
theorem retry_miss_succ (t : G) (k : ℕ) :
    1 - restartValue (prize 1 t) 0 (retry t) (k + 1) =
      (1 - (Fintype.card G : ℝ)⁻¹) * (1 - restartValue (prize 1 t) 0 (retry t) k) := by
  rw [retry_value_succ]
  ring

/-- With no deposit, restarting on every miss misses the target with
probability `(1 - 1/n) ^ (k + 1)` when `k` restarts are possible. -/
theorem retry_miss (t : G) (k : ℕ) :
    1 - restartValue (prize 1 t) 0 (retry t) k = (1 - (Fintype.card G : ℝ)⁻¹) ^ (k + 1) := by
  induction k with
  | zero =>
    show 1 - average (prize 1 t) = (1 - (Fintype.card G : ℝ)⁻¹) ^ (0 + 1)
    rw [average_prize]
    ring
  | succ k ih =>
    rw [retry_miss_succ, ih]
    ring

/-- The law of the output when a withheld value restarts the round and at most
`k` restarts remain: a uniform draw, kept or exchanged for the law with one
restart fewer. -/
def restarted (again : G → Bool) : ℕ → PMF G
  | 0 => PMF.uniformOfFintype G
  | k + 1 => (PMF.uniformOfFintype G).bind
      (fun g => bif again g then restarted again k else PMF.pure g)

/-- The uniform law on the group gives each output a probability of one over the number of
outputs. -/
theorem uniform_weight (g : G) :
    (PMF.uniformOfFintype G g).toReal = (Fintype.card G : ℝ)⁻¹ := by
  simp [PMF.uniformOfFintype_apply]

/-- The mean of any valuation under the uniform law is its average. -/
theorem mean_uniform (u : G → ℝ) :
    ∑ g, (PMF.uniformOfFintype G g).toReal * u g = average u := by
  have each : ∀ g : G,
      (PMF.uniformOfFintype G g).toReal * u g = (Fintype.card G : ℝ)⁻¹ * u g := by
    intro g
    rw [uniform_weight g]
  show ∑ g, (PMF.uniformOfFintype G g).toReal * u g = (Fintype.card G : ℝ)⁻¹ * ∑ g, u g
  rw [Finset.sum_congr rfl (fun g _ => each g), ← Finset.mul_sum]

/-- The mean of any valuation under the law concentrated on one output is its value at that
output. -/
theorem mean_pure (g : G) (u : G → ℝ) : ∑ h, (PMF.pure g h).toReal * u h = u g := by
  have each : ∀ h : G, (PMF.pure g h).toReal * u h = if h = g then u g else 0 := by
    intro h
    by_cases same : h = g
    · rw [ite_eq_left same, same, PMF.pure_apply_self]
      simp
    · rw [ite_eq_right same, PMF.pure_apply_of_ne g h same]
      simp
  rw [Finset.sum_congr rfl (fun h _ => each h), sum_single]

/-- The mean of `u` under a mixture is the weighted sum of its means under the
components. -/
theorem mean_bind (p : PMF G) (f : G → PMF G) (u : G → ℝ) :
    ∑ h, ((p.bind f) h).toReal * u h = ∑ x, (p x).toReal * ∑ h, ((f x) h).toReal * u h := by
  have mixed := Probability.bind_fintype_hasSum p f u
    (fun x => ∑ h, ((f x) h).toReal * u h) (fun x => hasSum_fintype _)
  exact (hasSum_fintype _).unique mixed

/-- Under any law on the outputs, the mean of a prize of one on a target is the probability of
that target. -/
theorem mean_indicator (p : PMF G) (t : G) : ∑ g, (p g).toReal * prize 1 t g = (p t).toReal := by
  have each : ∀ g : G, (p g).toReal * prize 1 t g = if g = t then (p t).toReal else 0 := by
    intro g
    show (p g).toReal * (if g = t then 1 else 0) = if g = t then (p t).toReal else 0
    by_cases same : g = t
    · rw [ite_eq_left same, ite_eq_left same, mul_one, same]
    · rw [ite_eq_right same, ite_eq_right same, mul_zero]
  rw [Finset.sum_congr rfl (fun g _ => each g), sum_single]

/-- With no deposit, the recursion is the mean of the value under the law of
the output. -/
theorem restarted_mean (u : G → ℝ) (again : G → Bool) (k : ℕ) :
    ∑ g, (restarted again k g).toReal * u g = restartValue u 0 again k := by
  induction k with
  | zero => exact mean_uniform u
  | succ k ih =>
    have branch : ∀ g : G,
        ∑ h, ((bif again g then restarted again k else PMF.pure g) h).toReal * u h =
          bif again g then restartValue u 0 again k - 0 else u g := by
      intro g
      cases again g with
      | false => exact mean_pure g u
      | true => exact ih.trans (sub_zero _).symm
    have inner : ∀ g : G,
        (PMF.uniformOfFintype G g).toReal *
            ∑ h, ((bif again g then restarted again k else PMF.pure g) h).toReal * u h =
          (PMF.uniformOfFintype G g).toReal *
            (bif again g then restartValue u 0 again k - 0 else u g) := by
      intro g
      rw [branch g]
    show ∑ g, (((PMF.uniformOfFintype G).bind
        (fun g => bif again g then restarted again k else PMF.pure g)) g).toReal * u g =
      average (fun g => bif again g then restartValue u 0 again k - 0 else u g)
    rw [mean_bind (PMF.uniformOfFintype G)
      (fun g => bif again g then restarted again k else PMF.pure g) u,
      Finset.sum_congr rfl (fun g _ => inner g)]
    exact mean_uniform _

/-- The probability of missing the target under the law of the output: with no
deposit and `k` possible restarts it is `(1 - 1/n) ^ (k + 1)`. -/
theorem restarted_miss (t : G) (k : ℕ) :
    1 - (restarted (retry t) k t).toReal = (1 - (Fintype.card G : ℝ)⁻¹) ^ (k + 1) := by
  rw [← mean_indicator (restarted (retry t) k) t, restarted_mean]
  exact retry_miss t k

end Dovetail.Consensus.CommitReveal
