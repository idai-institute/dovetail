import Dovetail.Consensus.CommitRevealRestart

/-! The commit-and-reveal beacon when a withholder is dropped and the round run again.

Under this rule a participant that withholds its value forfeits its deposit and
is dropped, and the round is run again with fresh values from the others. One
participant can therefore cause one rerun, and a coalition of `c` participants
at most `c`. The rule that leaves a withheld value out of the sum is called the
exclude rule below.

The rerun rule is compared with the exclude rule on the two measures the
certificate uses, the deposit that deters withholding and the probability the
withholding side can give a set of outputs.

* Deposit. The average of a valuation exceeds its value at any output by at
  most the largest difference between two outputs. So a deposit that deters
  withholding under the exclude rule deters it under rerun, for every valuation
  and any number of reruns. For a prize on one of `n` outputs the deposit
  `V / n` deters under rerun and does not deter under the exclude rule.
* Bias. With no deposit and `k` reruns, no rule gives a set holding a share
  `s` of the outputs a probability above `1 - (1 - s) ^ (k + 1)`, and
  rerunning on every miss attains it. The number of sums at which the exclude
  rule reaches the set, summed over the withheld value, gives exactly the bound
  for one rerun. So some withheld value does at least as well under the exclude
  rule as any rule does with one rerun; for a single target every nonzero
  value does strictly better.
* A coalition whose members withhold in turn gives a single target a
  probability of at most `(k + 1) / n` with `k` reruns.

The comparison of bias is over the withheld value and not value by value: a set
that subtracting the withheld value carries to itself cannot be favoured under
the exclude rule, and is favoured by a rerun whenever it is neither empty nor
everything.

As in the restart module, nothing here is an arena: the rule is analysed as a
decision problem for the withholding side, with a uniform output in every
round. The rule may differ from round to round. The cost of the extra rounds is
not modelled. -/
noncomputable section
namespace Dovetail.Consensus.CommitReveal
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The withholding side's expected payoff when a withholder is dropped and the
round is run again, with at most `k` reruns. In the round after which `j` reruns
remain possible, `rule j g` says whether the value is withheld on seeing that the
output would be `g`; each rerun forfeits `D`. -/
def rerunValue (u : G → ℝ) (D : ℝ) (rule : ℕ → G → Bool) : ℕ → ℝ
  | 0 => average u
  | k + 1 => average (fun g => bif rule k g then rerunValue u D rule k - D else u g)

/-- A rule that is the same in every round gives the restart recursion. -/
theorem rerunValue_const (u : G → ℝ) (D : ℝ) (again : G → Bool) (k : ℕ) :
    rerunValue u D (fun _ => again) k = restartValue u D again k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show average (fun g => bif again g then rerunValue u D (fun _ => again) k - D else u g) =
      average (fun g => bif again g then restartValue u D again k - D else u g)
    rw [ih]

/-- Never withholding is worth the average. -/
theorem rerun_never (u : G → ℝ) (D : ℝ) (k : ℕ) :
    rerunValue u D (fun _ _ => false) k = average u := by
  cases k <;> rfl

/-- The law of the output with at most `k` reruns: a uniform draw, kept or
exchanged for the law with one rerun fewer. -/
def rerunLaw (rule : ℕ → G → Bool) : ℕ → PMF G
  | 0 => PMF.uniformOfFintype G
  | k + 1 => (PMF.uniformOfFintype G).bind
      (fun g => bif rule k g then rerunLaw rule k else PMF.pure g)

/-- With no deposit, the recursion is the mean of the value under the law of
the output. -/
theorem rerunLaw_mean (u : G → ℝ) (rule : ℕ → G → Bool) (k : ℕ) :
    ∑ g, (rerunLaw rule k g).toReal * u g = rerunValue u 0 rule k := by
  induction k with
  | zero => exact mean_uniform u
  | succ k ih =>
    have branch : ∀ g : G,
        ∑ h, ((bif rule k g then rerunLaw rule k else PMF.pure g) h).toReal * u h =
          bif rule k g then rerunValue u 0 rule k - 0 else u g := by
      intro g
      cases rule k g with
      | false => exact mean_pure g u
      | true => exact ih.trans (sub_zero _).symm
    have inner : ∀ g : G,
        (PMF.uniformOfFintype G g).toReal *
            ∑ h, ((bif rule k g then rerunLaw rule k else PMF.pure g) h).toReal * u h =
          (PMF.uniformOfFintype G g).toReal *
            (bif rule k g then rerunValue u 0 rule k - 0 else u g) := by
      intro g
      rw [branch g]
    show ∑ g, (((PMF.uniformOfFintype G).bind
        (fun g => bif rule k g then rerunLaw rule k else PMF.pure g)) g).toReal * u g =
      average (fun g => bif rule k g then rerunValue u 0 rule k - 0 else u g)
    rw [mean_bind (PMF.uniformOfFintype G)
      (fun g => bif rule k g then rerunLaw rule k else PMF.pure g) u,
      Finset.sum_congr rfl (fun g _ => inner g)]
    exact mean_uniform _

/-! ### The deposit -/

/-- The average of a valuation exceeds its value at any output by at most the
largest difference between two outputs. -/
theorem average_gap_le (u : G → ℝ) (D : ℝ) (bounded : ∀ g g', u g - u g' ≤ D) (g : G) :
    average u - u g ≤ D := by
  have positive : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have each : ∀ g' ∈ (Finset.univ : Finset G), u g' ≤ u g + D := by
    intro g' _
    linarith [bounded g' g]
  have summed : ∑ g' : G, u g' ≤ ∑ _g' : G, (u g + D) := Finset.sum_le_sum each
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at summed
  have scaled : (Fintype.card G : ℝ)⁻¹ * ∑ g' : G, u g' ≤
      (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (u g + D)) :=
    mul_le_mul_of_nonneg_left summed (inv_nonneg.mpr positive.le)
  have cancel : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (u g + D)) = u g + D := by
    rw [← mul_assoc, inv_mul_cancel₀ positive.ne', one_mul]
  rw [cancel] at scaled
  show (Fintype.card G : ℝ)⁻¹ * (∑ g' : G, u g') - u g ≤ D
  linarith [scaled]

/-- If the deposit is at least the amount by which the average value exceeds
the value of any output, no rule does better than never withholding. -/
theorem rerun_reveal_best (u : G → ℝ) (D : ℝ) (covered : ∀ g, average u - u g ≤ D)
    (rule : ℕ → G → Bool) (k : ℕ) : rerunValue u D rule k ≤ average u := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    show average (fun g => bif rule k g then rerunValue u D rule k - D else u g) ≤ average u
    refine average_mono (fun g => ?_)
    show (bif rule k g then rerunValue u D rule k - D else u g) ≤ u g
    cases rule k g with
    | false => exact le_refl _
    | true =>
      show rerunValue u D rule k - D ≤ u g
      linarith [covered g]

/-- A deposit that deters withholding under the exclude rule, one that covers
the largest difference between two outputs, deters it under rerun. -/
theorem rerun_deterred_of_bounded (u : G → ℝ) (D : ℝ) (bounded : ∀ g g', u g - u g' ≤ D)
    (rule : ℕ → G → Bool) (k : ℕ) : rerunValue u D rule k ≤ average u :=
  rerun_reveal_best u D (average_gap_le u D bounded) rule k

/-- For a prize on one output and more than one possible output, the prize
divided by the size of the group is a deposit that deters withholding under
rerun and does not deter it under the exclude rule. -/
theorem rerun_deposit_smaller {V : ℝ} (positive : 0 < V) (several : 1 < Fintype.card G)
    {x : G} (nonzero : x ≠ 0) (t : G) :
    (∀ (rule : ℕ → G → Bool) (k : ℕ),
        rerunValue (prize V t) ((Fintype.card G : ℝ)⁻¹ * V) rule k ≤ average (prize V t)) ∧
      ∑ h, payoff (prize V t) ((Fintype.card G : ℝ)⁻¹ * V) x (fun _ => false) h <
        ∑ h, payoff (prize V t) ((Fintype.card G : ℝ)⁻¹ * V) x (greedy t) h := by
  have large : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast several
  have small : (Fintype.card G : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ large
  have gain := mul_pos (sub_pos.mpr small) positive
  have cheap : (Fintype.card G : ℝ)⁻¹ * V < V := by nlinarith [gain]
  refine ⟨fun rule k => ?_, withholding_pays V ((Fintype.card G : ℝ)⁻¹ * V) nonzero t cheap⟩
  exact rerun_reveal_best (prize V t) ((Fintype.card G : ℝ)⁻¹ * V)
    (fun g => prize_restart_covered positive.le (le_refl _) t g) rule k

/-! ### The probability of a set of outputs -/

/-- One if the output lies in `W` and zero otherwise. -/
def landsIn (W : Finset G) : G → ℝ := fun g => if g ∈ W then 1 else 0

/-- The share of the outputs that lie in `W`. -/
def density (W : Finset G) : ℝ := (Fintype.card G : ℝ)⁻¹ * (W.card : ℝ)

/-- The share of the outputs that a set holds is nonnegative. -/
theorem density_nonneg (W : Finset G) : 0 ≤ density W :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The share of the outputs that a set holds is at most one. -/
theorem density_le_one (W : Finset G) : density W ≤ 1 := by
  have within : (W.card : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ W
  exact inv_mul_le_one_of_le₀ within (Nat.cast_nonneg _)

/-- The average of a function that is `V` on `W` and `c` everywhere else. -/
theorem average_on (W : Finset G) (c V : ℝ) :
    average (fun g => if g ∈ W then V else c) = c + density W * (V - c) := by
  have pointwise : ∀ g : G, (if g ∈ W then V else c) = c + (if g ∈ W then V - c else 0) := by
    intro g
    by_cases member : g ∈ W
    · rw [if_pos member, if_pos member]
      ring
    · rw [if_neg member, if_neg member, add_zero]
  have counted : ∑ g : G, (if g ∈ W then V - c else 0) = (W.card : ℝ) * (V - c) := by
    rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul]
  have total : ∑ g : G, (if g ∈ W then V else c) =
      (Fintype.card G : ℝ) * c + (W.card : ℝ) * (V - c) := by
    rw [Finset.sum_congr rfl (fun g _ => pointwise g), Finset.sum_add_distrib, counted,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have positive : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have cancel : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * c) = c := by
    rw [← mul_assoc, inv_mul_cancel₀ positive, one_mul]
  show (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (if g ∈ W then V else c) =
    c + (Fintype.card G : ℝ)⁻¹ * (W.card : ℝ) * (V - c)
  rw [total, mul_add, cancel]
  ring

/-- The average over a uniform output of the indicator of a set is the share of the outputs the
set holds. -/
theorem average_landsIn (W : Finset G) : average (landsIn W) = density W := by
  have split := average_on W 0 1
  rw [sub_zero, mul_one, zero_add] at split
  exact split

/-- The indicator of a set, summed over all outputs, is the size of the set. -/
theorem landsIn_sum (W : Finset G) : ∑ g, landsIn W g = (W.card : ℝ) := by
  show ∑ g : G, (if g ∈ W then (1 : ℝ) else 0) = (W.card : ℝ)
  rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- With no deposit and `k` reruns, no rule gives `W` a probability above
`1 - (1 - density W) ^ (k + 1)`. -/
theorem rerun_event_le (W : Finset G) (rule : ℕ → G → Bool) (k : ℕ) :
    rerunValue (landsIn W) 0 rule k ≤ 1 - (1 - density W) ^ (k + 1) := by
  have low : 0 ≤ 1 - density W := sub_nonneg.mpr (density_le_one W)
  have high : 1 - density W ≤ 1 := by linarith [density_nonneg W]
  induction k with
  | zero =>
    have same : 1 - (1 - density W) ^ (0 + 1) = density W := by ring
    show average (landsIn W) ≤ 1 - (1 - density W) ^ (0 + 1)
    exact le_of_eq ((average_landsIn W).trans same.symm)
  | succ k ih =>
    have nonneg : 0 ≤ (1 - density W) ^ (k + 1) := pow_nonneg low _
    have below : (1 - density W) ^ (k + 1) ≤ 1 := pow_le_one₀ low high
    have step : ∀ g : G,
        (bif rule k g then rerunValue (landsIn W) 0 rule k - 0 else landsIn W g) ≤
          (if g ∈ W then 1 else 1 - (1 - density W) ^ (k + 1)) := by
      intro g
      by_cases member : g ∈ W
      · have inside : landsIn W g = 1 := if_pos member
        rw [if_pos member]
        cases rule k g with
        | false =>
          show landsIn W g ≤ 1
          exact le_of_eq inside
        | true =>
          show rerunValue (landsIn W) 0 rule k - 0 ≤ 1
          linarith [ih, nonneg]
      · have outside : landsIn W g = 0 := if_neg member
        rw [if_neg member]
        cases rule k g with
        | false =>
          show landsIn W g ≤ 1 - (1 - density W) ^ (k + 1)
          linarith [outside, below]
        | true =>
          show rerunValue (landsIn W) 0 rule k - 0 ≤ 1 - (1 - density W) ^ (k + 1)
          linarith [ih]
    have bound : average (fun g => bif rule k g then rerunValue (landsIn W) 0 rule k - 0
        else landsIn W g) ≤
          average (fun g => if g ∈ W then 1 else 1 - (1 - density W) ^ (k + 1)) :=
      average_mono step
    have split := average_on W (1 - (1 - density W) ^ (k + 1)) 1
    have closed : 1 - (1 - density W) ^ (k + 1) +
        density W * (1 - (1 - (1 - density W) ^ (k + 1))) =
          1 - (1 - density W) ^ (k + 1 + 1) := by
      ring
    show average (fun g => bif rule k g then rerunValue (landsIn W) 0 rule k - 0
      else landsIn W g) ≤ 1 - (1 - density W) ^ (k + 1 + 1)
    exact le_of_le_of_eq bound (split.trans closed)

/-- Withhold whenever the output would miss `W`, in every round. -/
def retryRule (W : Finset G) : ℕ → G → Bool := fun _ g => decide (g ∉ W)

/-- One more possible rerun, for the rule that withholds on a miss. -/
theorem retryRule_value_succ (W : Finset G) (k : ℕ) :
    rerunValue (landsIn W) 0 (retryRule W) (k + 1) =
      rerunValue (landsIn W) 0 (retryRule W) k +
        density W * (1 - rerunValue (landsIn W) 0 (retryRule W) k) := by
  have pointwise :
      (fun g => bif retryRule W k g then rerunValue (landsIn W) 0 (retryRule W) k - 0
        else landsIn W g) =
        (fun g => if g ∈ W then 1 else rerunValue (landsIn W) 0 (retryRule W) k) := by
    funext g
    show (bif retryRule W k g then rerunValue (landsIn W) 0 (retryRule W) k - 0
      else landsIn W g) = (if g ∈ W then 1 else rerunValue (landsIn W) 0 (retryRule W) k)
    by_cases member : g ∈ W
    · have decision : retryRule W k g = false :=
        decide_eq_false (fun outside => outside member)
      have kept : landsIn W g = 1 := if_pos member
      rw [decision, if_pos member]
      exact kept
    · have decision : retryRule W k g = true := decide_eq_true member
      rw [decision, if_neg member]
      show rerunValue (landsIn W) 0 (retryRule W) k - 0 =
        rerunValue (landsIn W) 0 (retryRule W) k
      exact sub_zero _
  show average (fun g => bif retryRule W k g then rerunValue (landsIn W) 0 (retryRule W) k - 0
    else landsIn W g) = rerunValue (landsIn W) 0 (retryRule W) k +
      density W * (1 - rerunValue (landsIn W) 0 (retryRule W) k)
  rw [pointwise]
  exact average_on W _ 1

/-- Withholding on every miss attains the bound: it misses `W` with probability
`(1 - density W) ^ (k + 1)`. -/
theorem retryRule_miss (W : Finset G) (k : ℕ) :
    1 - rerunValue (landsIn W) 0 (retryRule W) k = (1 - density W) ^ (k + 1) := by
  induction k with
  | zero =>
    show 1 - average (landsIn W) = (1 - density W) ^ (0 + 1)
    rw [average_landsIn]
    ring
  | succ k ih =>
    have step : 1 - rerunValue (landsIn W) 0 (retryRule W) (k + 1) =
        (1 - density W) * (1 - rerunValue (landsIn W) 0 (retryRule W) k) := by
      rw [retryRule_value_succ]
      ring
    rw [step, ih]
    ring

/-- The mean of `landsIn W` under a law is the probability the law gives `W`. -/
theorem mean_landsIn (p : PMF G) (W : Finset G) :
    ∑ g, (p g).toReal * landsIn W g = ∑ g ∈ W, (p g).toReal := by
  have each : ∀ g : G, (p g).toReal * landsIn W g = if g ∈ W then (p g).toReal else 0 := by
    intro g
    show (p g).toReal * (if g ∈ W then 1 else 0) = if g ∈ W then (p g).toReal else 0
    by_cases member : g ∈ W
    · rw [if_pos member, if_pos member, mul_one]
    · rw [if_neg member, if_neg member, mul_zero]
  rw [Finset.sum_congr rfl (fun g _ => each g), Finset.sum_ite_mem_eq]

/-- The bound for the law of the output itself. -/
theorem rerunLaw_event_le (W : Finset G) (rule : ℕ → G → Bool) (k : ℕ) :
    ∑ g ∈ W, (rerunLaw rule k g).toReal ≤ 1 - (1 - density W) ^ (k + 1) := by
  have mean := (mean_landsIn (rerunLaw rule k) W).symm.trans (rerunLaw_mean (landsIn W) rule k)
  rw [mean]
  exact rerun_event_le W rule k

/-- For the law of the output itself: with no deposit and `k` reruns, rerunning on every miss
leaves a set that holds a share `s` of the outputs unreached with probability exactly `(1 - s) ^
(k + 1)`. -/
theorem rerunLaw_retry_miss (W : Finset G) (k : ℕ) :
    1 - ∑ g ∈ W, (rerunLaw (retryRule W) k g).toReal = (1 - density W) ^ (k + 1) := by
  have mean := (mean_landsIn (rerunLaw (retryRule W) k) W).symm.trans
    (rerunLaw_mean (landsIn W) (retryRule W) k)
  rw [mean]
  exact retryRule_miss W k

/-! ### A single target -/

theorem landsIn_singleton (t : G) : landsIn ({t} : Finset G) = prize 1 t := by
  funext g
  show (if g ∈ ({t} : Finset G) then (1 : ℝ) else 0) = if g = t then 1 else 0
  by_cases same : g = t
  · rw [if_pos same, if_pos (Finset.mem_singleton.mpr same)]
  · rw [if_neg same, if_neg (fun member => same (Finset.mem_singleton.mp member))]

/-- A single output holds a share of one over the number of outputs. -/
theorem density_singleton (t : G) : density ({t} : Finset G) = (Fintype.card G : ℝ)⁻¹ := by
  show (Fintype.card G : ℝ)⁻¹ * ((({t} : Finset G).card : ℕ) : ℝ) = (Fintype.card G : ℝ)⁻¹
  rw [Finset.card_singleton, Nat.cast_one, mul_one]

/-- With no deposit and `k` reruns, no rule reaches a single target with
probability above `1 - (1 - 1/n) ^ (k + 1)`. -/
theorem rerun_target_le (t : G) (rule : ℕ → G → Bool) (k : ℕ) :
    rerunValue (prize 1 t) 0 rule k ≤ 1 - (1 - (Fintype.card G : ℝ)⁻¹) ^ (k + 1) := by
  have bound := rerun_event_le ({t} : Finset G) rule k
  rw [landsIn_singleton, density_singleton] at bound
  exact bound

/-- For the law of the output itself: with no deposit and `k` reruns, no rule gives a single
target a probability above `1 - (1 - 1/n) ^ (k + 1)`, where `n` is the number of outputs. -/
theorem rerunLaw_target_le (t : G) (rule : ℕ → G → Bool) (k : ℕ) :
    (rerunLaw rule k t).toReal ≤ 1 - (1 - (Fintype.card G : ℝ)⁻¹) ^ (k + 1) := by
  have mean := (mean_indicator (rerunLaw rule k) t).symm.trans
    (rerunLaw_mean (prize 1 t) rule k)
  rw [mean]
  exact rerun_target_le t rule k

/-- With `k` reruns a single target is at most `k + 1` times as likely as under
a uniform output. -/
theorem rerun_target_le_linear (t : G) (rule : ℕ → G → Bool) (k : ℕ) :
    rerunValue (prize 1 t) 0 rule k ≤ ((k : ℝ) + 1) * (Fintype.card G : ℝ)⁻¹ := by
  have small : (Fintype.card G : ℝ)⁻¹ ≤ 1 := by
    have within := density_le_one ({t} : Finset G)
    rw [density_singleton] at within
    exact within
  have wide : (-2 : ℝ) ≤ -(Fintype.card G : ℝ)⁻¹ := by linarith [small]
  have bernoulli := one_add_mul_le_pow wide (k + 1)
  have same : 1 + -(Fintype.card G : ℝ)⁻¹ = 1 - (Fintype.card G : ℝ)⁻¹ := by ring
  rw [same] at bernoulli
  push_cast at bernoulli
  have bound := rerun_target_le t rule k
  linarith [bernoulli, bound]

/-! ### Comparison with the exclude rule -/

/-- Under the exclude rule, withhold exactly when the sum of the other values
already lies in `W`. -/
def greedyOn (W : Finset G) : G → Bool := fun h => decide (h ∈ W)

/-- Under that rule the output lies in `W` when the sum does or the sum with
the withheld value does. -/
theorem greedyOn_lands (W : Finset G) (x h : G) :
    landsIn W (output h x (greedyOn W h)) =
      landsIn W h + landsIn W (h + x) - landsIn W h * landsIn W (h + x) := by
  by_cases member : h ∈ W
  · have decision : greedyOn W h = true := decide_eq_true member
    have here : landsIn W h = 1 := if_pos member
    have landed : landsIn W (output h x (greedyOn W h)) = 1 := by
      rw [decision]
      exact here
    rw [landed, here]
    ring
  · have decision : greedyOn W h = false := decide_eq_false member
    have here : landsIn W h = 0 := if_neg member
    have landed : landsIn W (output h x (greedyOn W h)) = landsIn W (h + x) := by
      rw [decision] <;> rfl
    rw [landed, here]
    ring

/-- The number of sums at which a rule reaches `W` under the exclude rule. -/
theorem hits_card_eq_sum (x : G) (rule : G → Bool) (W : Finset G) :
    ((hits x rule W).card : ℝ) = ∑ h, landsIn W (output h x (rule h)) := by
  show (((Finset.univ.filter (fun h => output h x (rule h) ∈ W)).card : ℕ) : ℝ) =
    ∑ h, (if output h x (rule h) ∈ W then (1 : ℝ) else 0)
  exact Finset.natCast_card_filter _ _

/-- For every set and every sum, the number of values that carry the sum into the set is the size
of the set. -/
theorem landsIn_shift_sum (W : Finset G) (h : G) :
    ∑ x, landsIn W (h + x) = (W.card : ℝ) := by
  have moved : ∑ x, landsIn W (h + x) = ∑ x, landsIn W (x + h) :=
    Finset.sum_congr rfl (fun x _ => congrArg (landsIn W) (add_comm h x))
  rw [moved, sum_translate h (landsIn W), landsIn_sum]

/-- The sums at which the exclude rule reaches `W`, counted over every withheld
value. -/
theorem exclusion_total (W : Finset G) :
    ∑ x, ((hits x (greedyOn W) W).card : ℝ) =
      2 * ((Fintype.card G : ℝ) * (W.card : ℝ)) - (W.card : ℝ) * (W.card : ℝ) := by
  have inner : ∀ x : G, ((hits x (greedyOn W) W).card : ℝ) =
      2 * (W.card : ℝ) - ∑ h, landsIn W h * landsIn W (h + x) := by
    intro x
    rw [hits_card_eq_sum, Finset.sum_congr rfl (fun h _ => greedyOn_lands W x h),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, landsIn_sum,
      sum_translate x (landsIn W), landsIn_sum]
    ring
  have overlap : ∑ x : G, ∑ h : G, landsIn W h * landsIn W (h + x) =
      (W.card : ℝ) * (W.card : ℝ) := by
    have swapped : ∑ x : G, ∑ h : G, landsIn W h * landsIn W (h + x) =
        ∑ h : G, ∑ x : G, landsIn W h * landsIn W (h + x) := Finset.sum_comm
    have each : ∀ h : G, ∑ x : G, landsIn W h * landsIn W (h + x) =
        landsIn W h * (W.card : ℝ) := by
      intro h
      rw [← Finset.mul_sum, landsIn_shift_sum]
    rw [swapped, Finset.sum_congr rfl (fun h _ => each h), ← Finset.sum_mul, landsIn_sum]
  rw [Finset.sum_congr rfl (fun x _ => inner x), Finset.sum_sub_distrib, overlap,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Averaged over the withheld value, the exclude rule gives `W` exactly the
probability that withholding on a miss gives it with one rerun. -/
theorem exclusion_average (W : Finset G) :
    (Fintype.card G : ℝ)⁻¹ *
        ∑ x, (Fintype.card G : ℝ)⁻¹ * ((hits x (greedyOn W) W).card : ℝ) =
      1 - (1 - density W) ^ 2 := by
  have positive : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have whole : (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ) = 1 := inv_mul_cancel₀ positive
  have expanded : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ)⁻¹ *
      (2 * ((Fintype.card G : ℝ) * (W.card : ℝ)) - (W.card : ℝ) * (W.card : ℝ))) =
      2 * ((Fintype.card G : ℝ)⁻¹ * (W.card : ℝ)) *
          ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)) -
        ((Fintype.card G : ℝ)⁻¹ * (W.card : ℝ)) ^ 2 := by
    ring
  rw [← Finset.mul_sum, exclusion_total, expanded, whole]
  show 2 * ((Fintype.card G : ℝ)⁻¹ * (W.card : ℝ)) * 1 -
      ((Fintype.card G : ℝ)⁻¹ * (W.card : ℝ)) ^ 2 =
    1 - (1 - (Fintype.card G : ℝ)⁻¹ * (W.card : ℝ)) ^ 2
  ring

/-- For some withheld value the exclude rule gives `W` at least the
probability that any rule gives it with one rerun. -/
theorem exclusion_some_value (W : Finset G) :
    ∃ x : G, 1 - (1 - density W) ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ * ((hits x (greedyOn W) W).card : ℝ) := by
  by_contra absent
  have each : ∀ x : G,
      (Fintype.card G : ℝ)⁻¹ * ((hits x (greedyOn W) W).card : ℝ) <
        1 - (1 - density W) ^ 2 := by
    intro x
    exact not_le.mp (fun enough => absent ⟨x, enough⟩)
  have summed : ∑ x : G, (Fintype.card G : ℝ)⁻¹ * ((hits x (greedyOn W) W).card : ℝ) <
      ∑ _x : G, (1 - (1 - density W) ^ 2) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => each x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at summed
  have positive : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have scaled := mul_lt_mul_of_pos_left summed (inv_pos.mpr positive)
  have cancel : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (1 - (1 - density W) ^ 2)) =
      1 - (1 - density W) ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ positive.ne', one_mul]
  rw [exclusion_average W, cancel] at scaled
  exact lt_irrefl _ scaled

/-- A single target: with any nonzero withheld value the exclude rule reaches
it at two sums, and with one rerun no rule reaches it that often. -/
theorem rerun_target_lt_exclusion {x : G} (nonzero : x ≠ 0) (t : G) (rule : ℕ → G → Bool) :
    rerunValue (prize 1 t) 0 rule 1 <
      (Fintype.card G : ℝ)⁻¹ * ((hits x (greedy t) {t}).card : ℝ) := by
  have positive : (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have bound := rerun_target_le t rule 1
  have square : 1 - (1 - (Fintype.card G : ℝ)⁻¹) ^ (1 + 1) =
      (Fintype.card G : ℝ)⁻¹ * 2 - (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ := by
    ring
  rw [square] at bound
  have twice : ((hits x (greedy t) {t}).card : ℝ) = 2 := by
    rw [greedy_hits_card nonzero t]
    norm_num
  rw [twice]
  linarith [mul_pos positive positive, bound]

/-! ### Where the exclude rule is the better one -/

/-- If subtracting the withheld value carries `W` to itself, no rule reaches
`W` at more sums than it has elements: the exclude rule cannot favour it. -/
theorem hits_invariant_card_le (x : G) (rule : G → Bool) (W : Finset G)
    (invariant : W.image (fun w => w - x) = W) : (hits x rule W).card ≤ W.card := by
  have covered := hits_subset x rule W
  rw [invariant, Finset.union_self] at covered
  exact Finset.card_le_card covered

/-- One rerun favours every set that is neither empty nor everything. -/
theorem rerun_gains (W : Finset G) (present : 0 < density W) (proper : density W < 1) :
    density W < rerunValue (landsIn W) 0 (retryRule W) 1 := by
  have miss := retryRule_miss W 1
  have square : (1 - density W) ^ (1 + 1) = 1 - 2 * density W + density W * density W := by
    ring
  rw [square] at miss
  nlinarith [mul_pos present (sub_pos.mpr proper), miss]

/-! ### The extra rounds -/

/-- When nothing is ever withheld the output is uniform, whatever number of
reruns is possible. -/
theorem rerunLaw_never (k : ℕ) :
    rerunLaw (fun (_ : ℕ) (_ : G) => false) k = PMF.uniformOfFintype G := by
  cases k with
  | zero => rfl
  | succ k =>
    show (PMF.uniformOfFintype G).bind (fun g => PMF.pure g) = PMF.uniformOfFintype G
    exact PMF.bind_pure (p := PMF.uniformOfFintype G)

/-- The expected number of reruns: one for each round in which the value is
withheld. -/
def rerunRounds (rule : ℕ → G → Bool) : ℕ → ℝ
  | 0 => 0
  | k + 1 => average (fun g => bif rule k g then 1 + rerunRounds rule k else 0)

/-- The average of a constant valuation over a uniform output is that constant. -/
theorem average_const (c : ℝ) : average (fun _ : G => c) = c := by
  have positive : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  show (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, c = c
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ positive,
    one_mul]

/-- When nothing is ever withheld no round is rerun. -/
theorem rerunRounds_never (k : ℕ) : rerunRounds (fun (_ : ℕ) (_ : G) => false) k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    show average (fun _ : G => (0 : ℝ)) = 0
    exact average_const 0

/-- No rule causes more reruns than are possible. -/
theorem rerunRounds_le (rule : ℕ → G → Bool) (k : ℕ) :
    0 ≤ rerunRounds rule k ∧ rerunRounds rule k ≤ (k : ℝ) := by
  induction k with
  | zero =>
    show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ ((0 : ℕ) : ℝ)
    exact ⟨le_refl 0, by norm_num⟩
  | succ k ih =>
    have low : ∀ g : G, (0 : ℝ) ≤ (bif rule k g then 1 + rerunRounds rule k else 0) := by
      intro g
      cases rule k g with
      | false => exact le_refl 0
      | true =>
        show (0 : ℝ) ≤ 1 + rerunRounds rule k
        linarith [ih.1]
    have high : ∀ g : G,
        (bif rule k g then 1 + rerunRounds rule k else 0) ≤ 1 + (k : ℝ) := by
      intro g
      have count : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      cases rule k g with
      | false =>
        show (0 : ℝ) ≤ 1 + (k : ℝ)
        linarith [count]
      | true =>
        show 1 + rerunRounds rule k ≤ 1 + (k : ℝ)
        linarith [ih.2]
    have below : average (fun _ : G => (0 : ℝ)) ≤
        average (fun g => bif rule k g then 1 + rerunRounds rule k else 0) := average_mono low
    have above : average (fun g => bif rule k g then 1 + rerunRounds rule k else 0) ≤
        average (fun _ : G => 1 + (k : ℝ)) := average_mono high
    rw [average_const] at below
    rw [average_const] at above
    have next : ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm]
    show 0 ≤ average (fun g => bif rule k g then 1 + rerunRounds rule k else 0) ∧
      average (fun g => bif rule k g then 1 + rerunRounds rule k else 0) ≤ ((k + 1 : ℕ) : ℝ)
    rw [next]
    exact ⟨below, above⟩

/-! ### Against a default output -/

/-- When a withheld value is replaced by a default output, the last revealer
obtains the default at every sum. With one rerun and more than one possible
output, no rule reaches a chosen output that often. -/
theorem rerun_target_lt_default (several : 1 < Fintype.card G) (d x : G)
    (rule : ℕ → G → Bool) :
    rerunValue (prize 1 d) 0 rule 1 <
      (Fintype.card G : ℝ)⁻¹ * ((hitsDefault d x (fun _ => true) {d}).card : ℝ) := by
  have large : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast several
  have small : (Fintype.card G : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ large
  have positive : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have forced : ((hitsDefault d x (fun _ => true) {d}).card : ℝ) = (Fintype.card G : ℝ) := by
    rw [default_forced_card]
  have whole : (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ) = 1 := inv_mul_cancel₀ positive
  have gap : 0 < (1 - (Fintype.card G : ℝ)⁻¹) ^ (1 + 1) := pow_pos (sub_pos.mpr small) (1 + 1)
  have bound := rerun_target_le d rule 1
  rw [forced, whole]
  linarith [gap, bound]

end Dovetail.Consensus.CommitReveal
