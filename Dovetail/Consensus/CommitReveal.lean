import Dovetail.Privacy.DiningCryptographers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A commit-and-reveal beacon and its last revealer.

Each participant commits to a value in a finite commutative group and then
reveals it; the output is the sum of the revealed values. A value that is
withheld is left out of the sum. The last participant sees the sum `h` of all
other values before deciding whether to reveal its own value `x`, so it chooses
between the outputs `h + x` and `h`.

If one of the other values is uniform and independent of the rest, `h` is
uniform. Against a uniform `h`:

* for every value, every withholding rule and every set of outcomes, the number
  of sums at which the output lands in the set is at most twice the size of the
  set, so one withholding option at most doubles any probability;
* for a single target outcome and a nonzero value the bound is attained;
* if no two outputs differ in payoff by more than the deposit forfeited on
  withholding, revealing is at least as good as withholding at every sum;
* with a prize for one outcome and a deposit below the prize, withholding
  exactly when the sum already is the target is strictly better in total.

Commitments are taken to be hiding and binding. There is one round, one
participant in the last position, and nothing is said about how a withheld
value is detected or the deposit collected. -/
noncomputable section
namespace Dovetail.Consensus.CommitReveal
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The output under the exclude rule: the last value is added only if revealed. -/
def output (h x : G) (withhold : Bool) : G := bif withhold then h else h + x

/-- A sum over the group does not change when its variable is shifted. -/
theorem sum_translate (c : G) (F : G → ℝ) : ∑ a, F (a + c) = ∑ a, F a := by
  simpa using Equiv.sum_comp (Equiv.addRight c) F

/-- One uniform honest value makes the sum uniform, whatever the others are. -/
theorem honest_uniform (c : G) :
    (PMF.uniformOfFintype G).map (fun a => a + c) = PMF.uniformOfFintype G := by
  have moved := Sampling.law_comp_equiv (Equiv.addRight c) (id : G → G)
  exact moved.trans (PMF.map_id _)

/-- Summing over the group a function that is `c` at one element and zero elsewhere gives `c`. -/
theorem sum_single (t : G) (c : ℝ) : ∑ h, (if h = t then c else 0) = c := by
  have single : ∑ h, (if h = t then c else 0) = (if t = t then c else 0) := by
    refine Finset.sum_eq_single t ?_ ?_
    · intro j _ other
      exact ite_eq_right other
    · intro absent
      exact absurd (Finset.mem_univ t) absent
  rw [single]
  exact ite_eq_left rfl

/-- The sums at which the output lands in `W`, for a value and a withholding rule. -/
def hits (x : G) (rule : G → Bool) (W : Finset G) : Finset G :=
  Finset.univ.filter (fun h => output h x (rule h) ∈ W)

/-- For every value, withholding rule and set of outcomes, the sums at which the output lands in
the set lie in the set or in its shift by the value. -/
theorem hits_subset (x : G) (rule : G → Bool) (W : Finset G) :
    hits x rule W ⊆ W ∪ W.image (fun w => w - x) := by
  intro h member
  have landed : output h x (rule h) ∈ W := (Finset.mem_filter.mp member).2
  cases decision : rule h with
  | true =>
    rw [decision] at landed
    have inside : h ∈ W := landed
    exact Finset.mem_union_left _ inside
  | false =>
    rw [decision] at landed
    have inside : h + x ∈ W := landed
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h + x, inside, by simp⟩)

/-- One withholding option at most doubles the number of favourable sums. -/
theorem hits_card_le (x : G) (rule : G → Bool) (W : Finset G) :
    (hits x rule W).card ≤ 2 * W.card := by
  calc (hits x rule W).card ≤ (W ∪ W.image (fun w => w - x)).card :=
        Finset.card_le_card (hits_subset x rule W)
    _ ≤ W.card + (W.image (fun w => w - x)).card := Finset.card_union_le _ _
    _ ≤ W.card + W.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * W.card := (two_mul _).symm

/-- Always revealing leaves the number of favourable sums at the size of the set. -/
theorem reveal_hits_card (x : G) (W : Finset G) :
    (hits x (fun _ => false) W).card = W.card := by
  have same : hits x (fun _ => false) W = W.image (fun w => w - x) := by
    ext h
    constructor
    · intro member
      have inside : h + x ∈ W := (Finset.mem_filter.mp member).2
      exact Finset.mem_image.mpr ⟨h + x, inside, by simp⟩
    · intro member
      obtain ⟨w, inside, shifted⟩ := Finset.mem_image.mp member
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
      show h + x ∈ W
      have back : h + x = w := by
        rw [← shifted]
        exact sub_add_cancel w x
      rw [back]
      exact inside
  rw [same]
  exact Finset.card_image_of_injective W sub_left_injective

/-- Withhold exactly when the sum of the other values already is the target. -/
def greedy (t : G) : G → Bool := fun h => decide (h = t)

/-- For a single target, withholding exactly when the sum already is the target reaches the
target at the target itself and at the target less the value, and at no other sum. -/
theorem greedy_hits (x t : G) : hits x (greedy t) {t} = {t, t - x} := by
  ext h
  constructor
  · intro member
    have landed : output h x (greedy t h) = t :=
      Finset.mem_singleton.mp (Finset.mem_filter.mp member).2
    by_cases same : h = t
    · exact Finset.mem_insert.mpr (Or.inl same)
    · have decision : greedy t h = false := decide_eq_false same
      rw [decision] at landed
      have moved : h + x = t := landed
      exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (eq_sub_of_add_eq moved)))
  · intro member
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, Finset.mem_singleton.mpr ?_⟩
    by_cases same : h = t
    · have decision : greedy t h = true := decide_eq_true same
      rw [decision]
      exact same
    · have decision : greedy t h = false := decide_eq_false same
      rw [decision]
      rcases Finset.mem_insert.mp member with target | other
      · exact absurd target same
      · have shifted : h = t - x := Finset.mem_singleton.mp other
        show h + x = t
        rw [shifted]
        exact sub_add_cancel t x

/-- The doubling bound is attained for a single target and a nonzero value. -/
theorem greedy_hits_card {x : G} (nonzero : x ≠ 0) (t : G) :
    (hits x (greedy t) {t}).card = 2 := by
  rw [greedy_hits]
  exact Finset.card_pair (fun same => nonzero (sub_eq_self.mp same.symm))

/-- The last revealer's payoff at the sum `h`: the value it attaches to the
output, less the deposit `D` if it withholds. -/
def payoff (u : G → ℝ) (D : ℝ) (x : G) (rule : G → Bool) (h : G) : ℝ :=
  u (output h x (rule h)) - (bif rule h then D else 0)

/-- If no two outputs differ in value by more than the deposit, revealing is at
least as good as any rule at every sum. -/
theorem reveal_dominates (u : G → ℝ) (D : ℝ) (bounded : ∀ g g', u g - u g' ≤ D) (x : G)
    (rule : G → Bool) (h : G) : payoff u D x rule h ≤ payoff u D x (fun _ => false) h := by
  cases decision : rule h with
  | true =>
    have left : payoff u D x rule h = u h - D := by
      show u (output h x (rule h)) - (bif rule h then D else 0) = u h - D
      rw [decision] <;> rfl
    have right : payoff u D x (fun _ => false) h = u (h + x) - 0 := rfl
    rw [left, right]
    linarith [bounded h (h + x)]
  | false =>
    have left : payoff u D x rule h = u (h + x) - 0 := by
      show u (output h x (rule h)) - (bif rule h then D else 0) = u (h + x) - 0
      rw [decision] <;> rfl
    have right : payoff u D x (fun _ => false) h = u (h + x) - 0 := rfl
    exact le_of_eq (left.trans right.symm)

/-- If no two outputs differ in value by more than the deposit, then for every value and
withholding rule the payoff summed over all sums is at most that of always revealing. -/
theorem reveal_dominates_total (u : G → ℝ) (D : ℝ) (bounded : ∀ g g', u g - u g' ≤ D)
    (x : G) (rule : G → Bool) :
    ∑ h, payoff u D x rule h ≤ ∑ h, payoff u D x (fun _ => false) h :=
  Finset.sum_le_sum (fun h _ => reveal_dominates u D bounded x rule h)

/-- A prize `V` for one outcome. -/
def prize (V : ℝ) (t : G) : G → ℝ := fun g => if g = t then V else 0

/-- With a prize on one target, always revealing wins the prize at exactly the sum that the value
carries to the target, and nothing at any other sum. -/
theorem reveal_payoff (V D : ℝ) (x t h : G) :
    payoff (prize V t) D x (fun _ => false) h = (if h = t - x then V else 0) := by
  show (if h + x = t then V else 0) - 0 = (if h = t - x then V else 0)
  rw [sub_zero]
  by_cases moved : h + x = t
  · rw [ite_eq_left moved, ite_eq_left (eq_sub_of_add_eq moved)]
  · have apart : ¬ h = t - x := by
      intro shifted
      apply moved
      rw [shifted]
      exact sub_add_cancel t x
    rw [ite_eq_right moved, ite_eq_right apart]

/-- With a prize on one target and a nonzero value, withholding exactly when the sum is the
target wins the prize less the deposit at that sum, the prize at the sum the value carries to the
target, and nothing elsewhere. -/
theorem greedy_payoff (V D : ℝ) {x : G} (nonzero : x ≠ 0) (t h : G) :
    payoff (prize V t) D x (greedy t) h =
      (if h = t then V - D else 0) + (if h = t - x then V else 0) := by
  by_cases same : h = t
  · have decision : greedy t h = true := decide_eq_true same
    have apart : ¬ h = t - x := by
      intro shifted
      apply nonzero
      rw [same] at shifted
      exact sub_eq_self.mp shifted.symm
    have left : payoff (prize V t) D x (greedy t) h = V - D := by
      show prize V t (output h x (greedy t h)) - (bif greedy t h then D else 0) = V - D
      rw [decision]
      show (if h = t then V else 0) - D = V - D
      rw [ite_eq_left same]
    rw [left, ite_eq_left same, ite_eq_right apart, add_zero]
  · have decision : greedy t h = false := decide_eq_false same
    have left : payoff (prize V t) D x (greedy t) h = (if h + x = t then V else 0) := by
      show prize V t (output h x (greedy t h)) - (bif greedy t h then D else 0) =
        (if h + x = t then V else 0)
      rw [decision]
      show (if h + x = t then V else 0) - 0 = (if h + x = t then V else 0)
      exact sub_zero _
    rw [left, ite_eq_right same, zero_add]
    by_cases moved : h + x = t
    · rw [ite_eq_left moved, ite_eq_left (eq_sub_of_add_eq moved)]
    · have apart : ¬ h = t - x := by
        intro shifted
        apply moved
        rw [shifted]
        exact sub_add_cancel t x
      rw [ite_eq_right moved, ite_eq_right apart]

/-- Always revealing wins the prize at one sum. -/
theorem reveal_total (V D : ℝ) (x t : G) :
    ∑ h, payoff (prize V t) D x (fun _ => false) h = V := by
  rw [Finset.sum_congr rfl (fun h _ => reveal_payoff V D x t h), sum_single]

/-- The greedy rule wins the prize at two sums and pays the deposit at one. -/
theorem greedy_total (V D : ℝ) {x : G} (nonzero : x ≠ 0) (t : G) :
    ∑ h, payoff (prize V t) D x (greedy t) h = 2 * V - D := by
  rw [Finset.sum_congr rfl (fun h _ => greedy_payoff V D nonzero t h), Finset.sum_add_distrib,
    sum_single, sum_single]
  ring

/-- With a deposit below the prize, withholding is strictly better in total. -/
theorem withholding_pays (V D : ℝ) {x : G} (nonzero : x ≠ 0) (t : G) (cheap : D < V) :
    ∑ h, payoff (prize V t) D x (fun _ => false) h <
      ∑ h, payoff (prize V t) D x (greedy t) h := by
  rw [reveal_total, greedy_total V D nonzero t]
  linarith

end Dovetail.Consensus.CommitReveal
