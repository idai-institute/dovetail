import Dovetail.Consensus.CommitReveal

/-! What a consumer of the commit-and-reveal beacon can rely on.

A consumer turns the beacon's output into an outcome, and the last revealer
attaches a value to each outcome. The results here are stated for the sum of
the other values being uniform, which holds as soon as one of them is.

With no deposit at all:

* under every committed value and every withholding rule, each output is at
  most twice as likely as under a uniform source, and so is every event on the
  output and every event on the consumer's outcome;
* the total of any non-negative function of the output is at most doubled;
* for a single target and a nonzero committed value, the target's probability
  is exactly doubled.

If the deposit covers the stake, meaning no two outcomes differ in value to the
last revealer by more than the deposit, revealing is at least as good as any
rule at every sum, and under revealing the output law is uniform.

For an election in which the output names the leader: under revealing every
participant is elected at exactly one sum. If participant `m` reveals last and
withholds exactly when the sum already names it, it is elected at two sums,
participant `m + x` at none, and every other participant at one.

A consumer that samples from a uniform seed can take the seed from the beacon
through any bijection without changing its law, provided the last value is
revealed. -/
noncomputable section
namespace Dovetail.Consensus.CommitReveal
open scoped BigOperators

/-- A consumer of the beacon: what it does with the output, and the value the
last revealer attaches to each outcome. -/
structure Consumer (G Outcome : Type) where
  use : G → Outcome
  stake : Outcome → ℝ

namespace Consumer
variable {G Outcome : Type}

/-- The value the last revealer attaches to each output. -/
def value (k : Consumer G Outcome) : G → ℝ := fun g => k.stake (k.use g)

/-- The deposit covers the stake: no two outcomes differ in value by more than it. -/
def Covered (k : Consumer G Outcome) (D : ℝ) : Prop := ∀ o o', k.stake o - k.stake o' ≤ D

end Consumer

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Whatever the last revealer does, the output is either the sum of the other values or that sum
plus its own value. -/
theorem output_cases (h x : G) (withhold : Bool) :
    output h x withhold = h ∨ output h x withhold = h + x := by
  cases withhold with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

/-- The law of the output when the sum of the other values is uniform. -/
def outputLaw (x : G) (rule : G → Bool) : PMF G :=
  Sampling.law (fun h => output h x (rule h))

/-- Sampling the sum itself, with nothing withheld or added, gives the uniform law on the group. -/
theorem uniform_law : Sampling.law (id : G → G) = PMF.uniformOfFintype G := PMF.map_id _

/-- When the output is the sum itself, every output arises from exactly one sum. -/
theorem count_id (y : G) : Sampling.count (id : G → G) y = 1 := by
  have same : (Finset.univ.filter (fun h : G => y = id h)) = {y} := by
    ext h
    constructor
    · intro member
      have found : y = h := (Finset.mem_filter.mp member).2
      exact Finset.mem_singleton.mpr found.symm
    · intro member
      have found : h = y := Finset.mem_singleton.mp member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, found.symm⟩
  show (Finset.univ.filter (fun h : G => y = id h)).card = 1
  rw [same]
  exact Finset.card_singleton y

/-- For any value and withholding rule, the number of sums that give a particular output is the
number of sums at which the output lands in the set holding only that output. -/
theorem count_output (x : G) (rule : G → Bool) (y : G) :
    Sampling.count (fun h => output h x (rule h)) y = (hits x rule {y}).card := by
  have same : (Finset.univ.filter (fun h => y = output h x (rule h))) = hits x rule {y} := by
    ext h
    constructor
    · intro member
      have found : y = output h x (rule h) := (Finset.mem_filter.mp member).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, Finset.mem_singleton.mpr found.symm⟩
    · intro member
      have found : output h x (rule h) = y :=
        Finset.mem_singleton.mp (Finset.mem_filter.mp member).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, found.symm⟩
  show (Finset.univ.filter (fun h => y = output h x (rule h))).card = _
  rw [same]

/-- Under any withholding rule, each output is at most twice as likely as under
a uniform source. -/
theorem output_likelihood (x : G) (rule : G → Bool) (y : G) :
    outputLaw x rule y ≤ 2 * PMF.uniformOfFintype G y := by
  have counted : Sampling.count (fun h => output h x (rule h)) y ≤
      2 * Sampling.count (id : G → G) y := by
    rw [count_output, count_id]
    have bound := hits_card_le x rule {y}
    rw [Finset.card_singleton] at bound
    exact bound
  have likely := Sampling.likelihood_of_counts (fun h => output h x (rule h)) (id : G → G) 2 y
    counted
  rw [uniform_law] at likely
  show Sampling.law (fun h => output h x (rule h)) y ≤ 2 * PMF.uniformOfFintype G y
  exact_mod_cast likely

/-- Every event on the output is at most twice as likely as under a uniform source. -/
theorem event_at_most_doubles (x : G) (rule : G → Bool) (B : Set G) :
    (outputLaw x rule).toOuterMeasure B ≤ 2 * (PMF.uniformOfFintype G).toOuterMeasure B :=
  Sampling.event_bound (output_likelihood x rule) B

/-- Every event on a consumer's outcome is at most twice as likely as it would
be with a uniform source. -/
theorem outcome_at_most_doubles {Outcome : Type} (use : G → Outcome) (x : G) (rule : G → Bool)
    (E : Set Outcome) :
    ((outputLaw x rule).map use).toOuterMeasure E ≤
      2 * ((PMF.uniformOfFintype G).map use).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact event_at_most_doubles x rule (use ⁻¹' E)

/-- For a single target and a nonzero committed value, withholding when the sum
already is the target doubles the target's probability exactly. -/
theorem greedy_target_probability {x : G} (nonzero : x ≠ 0) (t : G) :
    outputLaw x (greedy t) t = 2 / Fintype.card G := by
  show Sampling.law (fun h => output h x (greedy t h)) t = 2 / Fintype.card G
  rw [Sampling.law_apply, count_output, greedy_hits_card nonzero t]
  norm_num

/-- Under revealing the output is uniform. -/
theorem reveal_law (x : G) : outputLaw x (fun _ => false) = PMF.uniformOfFintype G := by
  show (PMF.uniformOfFintype G).map (fun a => a + x) = PMF.uniformOfFintype G
  exact honest_uniform x

/-- Under revealing a consumer's outcome has the law a uniform source would give. -/
theorem reveal_outcome_law {Outcome : Type} (use : G → Outcome) (x : G) :
    (outputLaw x (fun _ => false)).map use = (PMF.uniformOfFintype G).map use := by
  rw [reveal_law]

/-- The total of any non-negative function of the output is at most doubled. -/
theorem loss_at_most_doubles (f : G → ℝ) (nonneg : ∀ g, 0 ≤ f g) (x : G) (rule : G → Bool) :
    ∑ h, f (output h x (rule h)) ≤ 2 * ∑ g, f g := by
  have each : ∀ h ∈ (Finset.univ : Finset G),
      f (output h x (rule h)) ≤ f h + f (h + x) := by
    intro h _
    rcases output_cases h x (rule h) with value | value
    · rw [value]
      linarith [nonneg (h + x)]
    · rw [value]
      linarith [nonneg h]
  calc ∑ h, f (output h x (rule h)) ≤ ∑ h, (f h + f (h + x)) := Finset.sum_le_sum each
    _ = ∑ h, f h + ∑ h, f (h + x) := Finset.sum_add_distrib
    _ = 2 * ∑ g, f g := by
      rw [sum_translate x f]
      ring

/-- If the deposit covers the stake, revealing is at least as good as any rule
at every sum. -/
theorem Consumer.covered_reveal {Outcome : Type} (k : Consumer G Outcome) (D : ℝ)
    (covered : k.Covered D) (x : G) (rule : G → Bool) (h : G) :
    payoff k.value D x rule h ≤ payoff k.value D x (fun _ => false) h :=
  reveal_dominates k.value D (fun g g' => covered (k.use g) (k.use g')) x rule h

/-- A prize between zero and the deposit is a stake the deposit covers. -/
theorem prize_spread {V D : ℝ} (nonneg : 0 ≤ V) (covered : V ≤ D) (t g g' : G) :
    prize V t g - prize V t g' ≤ D := by
  have upper : prize V t g ≤ V := by
    show (if g = t then V else 0) ≤ V
    by_cases same : g = t
    · have value : (if g = t then V else 0) = V := ite_eq_left same
      exact le_of_eq value
    · have value : (if g = t then V else 0) = 0 := ite_eq_right same
      exact (le_of_eq value).trans nonneg
  have lower : 0 ≤ prize V t g' := by
    show 0 ≤ (if g' = t then V else 0)
    by_cases same : g' = t
    · have value : (if g' = t then V else 0) = V := ite_eq_left same
      exact nonneg.trans (le_of_eq value.symm)
    · have value : (if g' = t then V else 0) = 0 := ite_eq_right same
      exact le_of_eq value.symm
  linarith

/-- The election: the output names the leader, and participant `m`, who reveals
last, wins `V` if elected. -/
def election (m : G) (V : ℝ) : Consumer G G := ⟨id, prize V m⟩

/-- In the election, the last revealer's value for an output is the prize when the output names
it and nothing otherwise. -/
theorem election_value (m : G) (V : ℝ) : (election m V).value = prize V m := rfl

/-- In the election, a deposit at least as large as a nonnegative prize covers the stake. -/
theorem election_covered {V D : ℝ} (nonneg : 0 ≤ V) (covered : V ≤ D) (m : G) :
    (election m V).Covered D := fun o o' => prize_spread nonneg covered m o o'

/-- Under revealing every participant is elected at exactly one sum. -/
theorem reveal_elects_once (x p : G) : (hits x (fun _ => false) {p}).card = 1 := by
  rw [reveal_hits_card]
  exact Finset.card_singleton p

/-- If the last revealer withholds when the sum already names it, the
participant `m + x` is elected at no sum. -/
theorem greedy_victim {x : G} (nonzero : x ≠ 0) (m h : G) : h ∉ hits x (greedy m) {m + x} := by
  intro member
  have landed : output h x (greedy m h) = m + x :=
    Finset.mem_singleton.mp (Finset.mem_filter.mp member).2
  by_cases same : h = m
  · have decision : greedy m h = true := decide_eq_true same
    rw [decision] at landed
    have stayed : h = m + x := landed
    have fixed : m + 0 = m + x := (add_zero m).trans (same.symm.trans stayed)
    exact nonzero (add_left_cancel fixed).symm
  · have decision : greedy m h = false := decide_eq_false same
    rw [decision] at landed
    have moved : h + x = m + x := landed
    exact same (add_right_cancel moved)

/-- In the election, when the last revealer has a nonzero value and withholds exactly when the
sum already names it, the participant that revealing would then have elected is elected at no
sum. -/
theorem greedy_victim_card {x : G} (nonzero : x ≠ 0) (m : G) :
    (hits x (greedy m) {m + x}).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem (greedy_victim nonzero m))

/-- Every participant other than the last revealer and `m + x` is elected at
the same single sum as under revealing. -/
theorem greedy_bystander (x m : G) {p : G} (other : p ≠ m) (spared : p ≠ m + x) :
    hits x (greedy m) {p} = {p - x} := by
  ext h
  constructor
  · intro member
    have landed : output h x (greedy m h) = p :=
      Finset.mem_singleton.mp (Finset.mem_filter.mp member).2
    by_cases same : h = m
    · have decision : greedy m h = true := decide_eq_true same
      rw [decision] at landed
      have stayed : h = p := landed
      exact absurd (stayed.symm.trans same) other
    · have decision : greedy m h = false := decide_eq_false same
      rw [decision] at landed
      have moved : h + x = p := landed
      exact Finset.mem_singleton.mpr (eq_sub_of_add_eq moved)
  · intro member
    have shifted : h = p - x := Finset.mem_singleton.mp member
    have back : h + x = p := by
      rw [shifted]
      exact sub_add_cancel p x
    have apart : ¬ h = m := by
      intro same
      apply spared
      rw [← same]
      exact back.symm
    have decision : greedy m h = false := decide_eq_false apart
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, Finset.mem_singleton.mpr ?_⟩
    rw [decision]
    exact back

/-- In the election, when the last revealer withholds exactly when the sum already names it,
every participant other than itself and the one it displaces is still elected at exactly one sum. -/
theorem greedy_bystander_card (x m : G) {p : G} (other : p ≠ m) (spared : p ≠ m + x) :
    (hits x (greedy m) {p}).card = 1 := by
  rw [greedy_bystander x m other spared]
  exact Finset.card_singleton (p - x)

/-- Decoding the seeds through a bijection does not change how often an outcome occurs. -/
theorem count_decode {Seed Outcome : Type} [Fintype Seed] [Nonempty Seed] [DecidableEq Outcome]
    (decode : G ≃ Seed) (sampler : Seed → Outcome) (y : Outcome) :
    Sampling.count (fun a => sampler (decode a)) y = Sampling.count sampler y := by
  unfold Sampling.count
  refine Finset.card_bij (fun a _ => decode a) ?_ ?_ ?_
  · intro a member
    rw [Finset.mem_filter] at member ⊢
    exact ⟨Finset.mem_univ _, member.2⟩
  · intro a _ b _ same
    exact decode.injective same
  · intro t member
    rw [Finset.mem_filter] at member
    refine ⟨decode.symm t, ?_, decode.apply_symm_apply t⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show y = sampler (decode (decode.symm t))
    rw [decode.apply_symm_apply]
    exact member.2

/-- A consumer that samples from a uniform seed can take its seed from the
beacon through any bijection: when the last value is revealed, so that the
output is a uniform value plus a constant, its law is unchanged. -/
theorem seed_from_beacon {Seed Outcome : Type} [Fintype Seed] [Nonempty Seed]
    [DecidableEq Outcome] (decode : G ≃ Seed) (sampler : Seed → Outcome) (c : G) :
    Sampling.law (fun a : G => sampler (decode (a + c))) = Sampling.law sampler := by
  have shifted : Sampling.law (fun a : G => sampler (decode (a + c))) =
      Sampling.law (fun a : G => sampler (decode a)) :=
    Sampling.law_comp_equiv (Equiv.addRight c) (fun a : G => sampler (decode a))
  rw [shifted]
  ext y
  rw [Sampling.law_apply, Sampling.law_apply, count_decode decode sampler y,
    Fintype.card_congr decode]

end Dovetail.Consensus.CommitReveal
