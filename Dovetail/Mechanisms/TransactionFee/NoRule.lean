import Dovetail.Mechanisms.TransactionFee.BaseFee

/-! No bidding rule for a contested slot.

Under the burned base fee a user has a rule for its bid that uses its own value
only, and `Dominant` shows the rule is best whatever the others bid, as long as
the block has room. This file shows what is lost when the block does not have
room. One slot, two users, and both value inclusion above the base fee plus the
producer's cost. The first-price auction, with a base fee of zero, is in this
case whenever two users want the one slot.

A profile of bids is stable if the producer has a block that is best for it and
no user gains for certain by changing its bid: for every change by one user,
some block that is best for the producer afterwards leaves that user no better
off. This is the weakest reading of an equilibrium, since every tie of the
producer's is broken against the user who deviates, so that a profile that is
not stable is not an equilibrium on any reading.

Results, for every base fee and cost:

* if both users have the same value, a stable profile has both bidding exactly
  that value, so the users keep nothing and the producer takes the whole margin;
* a user that bids its value against a lower bid gains for certain by bidding
  halfway between the two, so bidding one's value is not stable when the values
  differ;
* hence no rule that gives each user a bid as a function of its own value is
  stable at every pair of values: for any two rules, one of three pairs of
  values built from two amounts is not stable;
* stable bids do exist at every pair of values, but they use both values: both
  users bid the lower value and the user with the higher value is included.

So in a contested slot a user has to know what the other is willing to pay.
That is the bidding problem of the first-price auction, and the reason no
statement about joint deviations from honest bidding is made for it.

The argument takes a bid halfway between two amounts, so it is for amounts that
can be divided. It is not carried to the arena, where amounts are whole numbers.
Rules that randomise, and equilibria under a prior on the values, are not
covered. -/
noncomputable section
namespace Dovetail.Mechanisms.TransactionFee
open scoped BigOperators

variable {n : ℕ}

/-- A block the producer is content to build: it is feasible and no feasible
block gives the producer more. -/
def Best (s : Setting) (bids : Fin n → ℚ) (B : Block n) : Prop :=
  B.Feasible s bids ∧
    ∀ B' : Block n, B'.Feasible s bids → producerUtility s bids B' ≤ producerUtility s bids B

/-- A block the producer is content to build is feasible. -/
theorem Best.feasible {s : Setting} {bids : Fin n → ℚ} {B : Block n} (best : Best s bids B) :
    B.Feasible s bids := by
  have both : B.Feasible s bids ∧ ∀ B' : Block n, B'.Feasible s bids →
      producerUtility s bids B' ≤ producerUtility s bids B := best
  exact both.1

/-- No feasible block gives the producer more than a block it is content to build. -/
theorem Best.optimal {s : Setting} {bids : Fin n → ℚ} {B : Block n} (best : Best s bids B)
    (B' : Block n) (feasible : B'.Feasible s bids) :
    producerUtility s bids B' ≤ producerUtility s bids B := by
  have both : B.Feasible s bids ∧ ∀ B'' : Block n, B''.Feasible s bids →
      producerUtility s bids B'' ≤ producerUtility s bids B := best
  exact both.2 B' feasible

/-- No user gains for certain by changing its bid: after any change by one
user, some block that is best for the producer leaves that user with no more
than it has under `B`. -/
def Steady (s : Setting) (values bids : Fin n → ℚ) (B : Block n) : Prop :=
  ∀ (i : Fin n) (changed : Fin n → ℚ), (∀ j, j ≠ i → changed j = bids j) →
    ∃ B' : Block n, Best s changed B' ∧
      userUtility values changed B' i ≤ userUtility values bids B i

/-- A profile of bids is stable at given values: the producer has a best block
under which no user gains for certain by changing its bid. -/
def Stable (s : Setting) (values bids : Fin n → ℚ) : Prop :=
  ∃ B : Block n, Best s bids B ∧ Steady s values bids B

/-- A block with one user's transaction and nothing else earns the producer the
margin on that bid. -/
theorem single_utility (s : Setting) (bids : Fin n → ℚ) (i : Fin n) :
    producerUtility s bids ⟨{i}, 0⟩ = bids i - s.base - s.cost := by
  have single : ∑ j, (if j ∈ ({i} : Finset (Fin n)) then bids j - s.base - s.cost else 0) =
      (if i ∈ ({i} : Finset (Fin n)) then bids i - s.base - s.cost else 0) := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j _ other
      exact ite_eq_right (fun member => other (Finset.mem_singleton.mp member))
    · intro missing
      exact absurd (Finset.mem_univ i) missing
  have own : (if i ∈ ({i} : Finset (Fin n)) then bids i - s.base - s.cost else 0) =
      bids i - s.base - s.cost := ite_eq_left (Finset.mem_singleton_self i)
  show ∑ j, (if j ∈ ({i} : Finset (Fin n)) then bids j - s.base - s.cost else 0) -
    ((0 : ℕ) : ℚ) * (s.base + s.cost) = bids i - s.base - s.cost
  rw [single, own]
  norm_num

/-- A block with one valid transaction is feasible when there is a slot. -/
theorem single_feasible (s : Setting) (bids : Fin n → ℚ) (i : Fin n) (room : 1 ≤ s.capacity)
    (valid : s.base ≤ bids i) : (⟨{i}, 0⟩ : Block n).Feasible s bids := by
  show (∀ j ∈ ({i} : Finset (Fin n)), s.base ≤ bids j) ∧
    ({i} : Finset (Fin n)).card + 0 ≤ s.capacity
  refine ⟨?_, ?_⟩
  · intro j member
    have same : j = i := Finset.mem_singleton.mp member
    rw [same]
    exact valid
  · rw [Finset.card_singleton]
    omega

/-- With one slot, a feasible block earns the producer nothing, or at most the
margin on a transaction in it. -/
theorem one_slot_cases (s : Setting) (bids : Fin n → ℚ) (B : Block n) (slot : s.capacity = 1)
    (feasible : B.Feasible s bids) :
    producerUtility s bids B ≤ 0 ∨
      ∃ k ∈ B.included, producerUtility s bids B ≤ bids k - s.base - s.cost := by
  have both : (∀ i ∈ B.included, s.base ≤ bids i) ∧
      B.included.card + B.fakes ≤ s.capacity := feasible
  have fits := both.2
  have small : B.included.card ≤ 1 := by omega
  have same := Finset.card_le_one.mp small
  have fakes : 0 ≤ (B.fakes : ℚ) * (s.base + s.cost) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg s.base_nonneg s.cost_nonneg)
  have unfolded : producerUtility s bids B =
      ∑ k, (if k ∈ B.included then bids k - s.base - s.cost else 0) -
        (B.fakes : ℚ) * (s.base + s.cost) := rfl
  by_cases occupied : ∃ j, j ∈ B.included
  · obtain ⟨j, member⟩ := occupied
    have single : ∑ k, (if k ∈ B.included then bids k - s.base - s.cost else 0) =
        (if j ∈ B.included then bids j - s.base - s.cost else 0) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro k _ other
        exact ite_eq_right (fun inside => other (same k inside j member))
      · intro missing
        exact absurd (Finset.mem_univ j) missing
    have taken : (if j ∈ B.included then bids j - s.base - s.cost else 0) =
        bids j - s.base - s.cost := ite_eq_left member
    refine Or.inr ⟨j, member, ?_⟩
    rw [unfolded, single, taken]
    linarith
  · have nothing : ∑ k, (if k ∈ B.included then bids k - s.base - s.cost else 0) = 0 :=
      Finset.sum_eq_zero (fun k _ => ite_eq_right (fun inside => occupied ⟨k, inside⟩))
    refine Or.inl ?_
    rw [unfolded, nothing]
    linarith

/-- With one slot, a bid above the base fee plus the cost and strictly above
every other bid is in every block that is best for the producer. -/
theorem top_included (s : Setting) (bids : Fin n → ℚ) (i : Fin n) (slot : s.capacity = 1)
    (high : s.base + s.cost < bids i) (top : ∀ m, m ≠ i → bids m < bids i)
    (B : Block n) (best : Best s bids B) : i ∈ B.included := by
  by_contra absent
  have alone : (⟨{i}, 0⟩ : Block n).Feasible s bids :=
    single_feasible s bids i (by omega) (by linarith [s.cost_nonneg])
  have least := best.optimal ⟨{i}, 0⟩ alone
  have value := single_utility s bids i
  rw [value] at least
  rcases one_slot_cases s bids B slot best.feasible with flat | ⟨k, member, bound⟩
  · linarith
  · have other : k ≠ i := by
      intro same
      rw [same] at member
      exact absent member
    have below := top k other
    linarith

/-- With one slot, a block holding only a bid that covers the base fee and the
cost and is no lower than the other user's bid is best for the producer. -/
theorem single_best (s : Setting) (slot : s.capacity = 1) (bids : Fin n → ℚ) (k l : Fin n)
    (two : ∀ m, m = k ∨ m = l) (covers : s.base + s.cost ≤ bids k)
    (top : bids l ≤ bids k) : Best s bids ⟨{k}, 0⟩ := by
  have alone : (⟨{k}, 0⟩ : Block n).Feasible s bids :=
    single_feasible s bids k (by omega) (by linarith [s.cost_nonneg])
  show (⟨{k}, 0⟩ : Block n).Feasible s bids ∧ ∀ B' : Block n, B'.Feasible s bids →
    producerUtility s bids B' ≤ producerUtility s bids ⟨{k}, 0⟩
  refine ⟨alone, ?_⟩
  intro B' feasible
  have value := single_utility s bids k
  rw [value]
  rcases one_slot_cases s bids B' slot feasible with flat | ⟨m, member, bound⟩
  · linarith
  · rcases two m with same | same
    · rw [same] at bound
      exact bound
    · rw [same] at bound
      linarith

/-- In a steady profile no user has a loss: a bid below the base fee is never
included. -/
theorem steady_nonneg (s : Setting) (values bids : Fin n → ℚ) (B : Block n)
    (steady : Steady s values bids B) (i : Fin n) : 0 ≤ userUtility values bids B i := by
  obtain ⟨B', best, capped⟩ := steady i (Function.update bids i (s.base - 1))
    (fun j other => Function.update_of_ne other _ _)
  have out : i ∉ B'.included := by
    intro member
    have both : (∀ k ∈ B'.included, s.base ≤ Function.update bids i (s.base - 1) k) ∧
        B'.included.card + B'.fakes ≤ s.capacity := best.feasible
    have valid := both.1 i member
    rw [Function.update_self] at valid
    linarith
  have idle : userUtility values (Function.update bids i (s.base - 1)) B' i = 0 :=
    ite_eq_right out
  rw [idle] at capped
  exact capped

/-- In a steady profile with one slot, a user has at least what it would get
from any bid above the base fee plus the cost and above every other bid. -/
theorem steady_overbid (s : Setting) (values bids : Fin n → ℚ) (B : Block n)
    (slot : s.capacity = 1) (steady : Steady s values bids B) (k : Fin n) (b : ℚ)
    (high : s.base + s.cost < b) (top : ∀ m, m ≠ k → bids m < b) :
    values k - b ≤ userUtility values bids B k := by
  obtain ⟨B', best, capped⟩ := steady k (Function.update bids k b)
    (fun j other => Function.update_of_ne other _ _)
  have own : Function.update bids k b k = b := Function.update_self k b bids
  have member : k ∈ B'.included := by
    refine top_included s (Function.update bids k b) k slot ?_ ?_ B' best
    · rw [own]
      exact high
    · intro m other
      rw [own, Function.update_of_ne other]
      exact top m other
  have paid : userUtility values (Function.update bids k b) B' k =
      values k - Function.update bids k b k := ite_eq_left member
  rw [paid, own] at capped
  exact capped

/-- If no amount above both `τ` and `c` is below `v`, and `τ` is below `v`,
then `c` is at least `v`. -/
theorem value_le_of_no_gap (τ v c : ℚ) (worth : τ < v)
    (flat : ∀ b : ℚ, τ < b → c < b → v - b ≤ 0) : v ≤ c := by
  by_contra short
  have low : c < v := not_le.mp short
  have under : max c τ < v := max_lt low worth
  have middle := flat ((max c τ + v) / 2) (by linarith [le_max_right c τ])
    (by linarith [le_max_left c τ])
  linarith

/-- One slot, two users with the same value above the base fee plus the cost,
and a steady profile under a best block that leaves user `k` out. Then both
bid exactly the value. -/
theorem equal_values_absent (s : Setting) (slot : s.capacity = 1) (values bids : Fin n → ℚ)
    (v : ℚ) (k l : Fin n) (two : ∀ m, m = k ∨ m = l) (equal : ∀ m, values m = v)
    (worth : s.base + s.cost < v) (B : Block n) (best : Best s bids B)
    (steady : Steady s values bids B) (absent : k ∉ B.included) :
    bids k = v ∧ bids l = v := by
  have idle : userUtility values bids B k = 0 := ite_eq_right absent
  have lHigh : v ≤ bids l := by
    refine value_le_of_no_gap (s.base + s.cost) v (bids l) worth ?_
    intro b high above
    have top : ∀ m, m ≠ k → bids m < b := by
      intro m other
      rcases two m with same | same
      · exact absurd same other
      · rw [same]
        exact above
    have gain := steady_overbid s values bids B slot steady k b high top
    rw [idle, equal k] at gain
    exact gain
  have lIn : l ∈ B.included := by
    by_contra lAbsent
    have empty : producerUtility s bids B ≤ 0 := by
      rcases one_slot_cases s bids B slot best.feasible with flat | ⟨m, member, _⟩
      · exact flat
      · rcases two m with same | same
        · rw [same] at member
          exact absurd member absent
        · rw [same] at member
          exact absurd member lAbsent
    have alone : (⟨{l}, 0⟩ : Block n).Feasible s bids :=
      single_feasible s bids l (by omega) (by linarith [s.cost_nonneg])
    have least := best.optimal ⟨{l}, 0⟩ alone
    have value := single_utility s bids l
    rw [value] at least
    linarith
  have paid : userUtility values bids B l = values l - bids l := ite_eq_left lIn
  have nonneg := steady_nonneg s values bids B steady l
  rw [paid, equal l] at nonneg
  have lValue : bids l = v := le_antisymm (by linarith) lHigh
  have kHigh : v ≤ bids k := by
    refine value_le_of_no_gap (s.base + s.cost) v (bids k) worth ?_
    intro b high above
    have top : ∀ m, m ≠ l → bids m < b := by
      intro m other
      rcases two m with same | same
      · rw [same]
        exact above
      · exact absurd same other
    have gain := steady_overbid s values bids B slot steady l b high top
    rw [paid, equal l, lValue] at gain
    linarith
  have kLow : bids k ≤ bids l := by
    have alone : (⟨{k}, 0⟩ : Block n).Feasible s bids :=
      single_feasible s bids k (by omega) (by linarith [s.cost_nonneg])
    have least := best.optimal ⟨{k}, 0⟩ alone
    have value := single_utility s bids k
    rw [value] at least
    rcases one_slot_cases s bids B slot best.feasible with flat | ⟨m, member, bound⟩
    · linarith
    · rcases two m with same | same
      · rw [same] at member
        exact absurd member absent
      · rw [same] at bound
        linarith
  exact ⟨le_antisymm (by linarith) kHigh, lValue⟩

/-- One slot and two users with the same value above the base fee plus the
cost: a stable profile has both bidding exactly that value. The users keep
nothing. -/
theorem equal_values_stable_bids (s : Setting) (slot : s.capacity = 1)
    (values bids : Fin n → ℚ) (v : ℚ) (i j : Fin n) (distinct : i ≠ j)
    (two : ∀ m, m = i ∨ m = j) (equal : ∀ m, values m = v) (worth : s.base + s.cost < v)
    (stable : Stable s values bids) : bids i = v ∧ bids j = v := by
  have unfolded : ∃ B : Block n, Best s bids B ∧ Steady s values bids B := stable
  obtain ⟨B, best, steady⟩ := unfolded
  by_cases member : i ∈ B.included
  · have absent : j ∉ B.included := by
      intro other
      have both : (∀ k ∈ B.included, s.base ≤ bids k) ∧
          B.included.card + B.fakes ≤ s.capacity := best.feasible
      have fits := both.2
      have small : B.included.card ≤ 1 := by omega
      exact distinct (Finset.card_le_one.mp small i member j other)
    have result := equal_values_absent s slot values bids v j i (fun m => (two m).symm)
      equal worth B best steady absent
    exact ⟨result.2, result.1⟩
  · exact equal_values_absent s slot values bids v i j two equal worth B best steady member

/-- Bidding one's value is not stable when the values differ. With one slot, a
user that bids its value `v` against a lower bid `w` above the base fee plus
the cost is included and keeps nothing; bidding halfway between the two it is
still in every block that is best for the producer, and keeps half the
difference. -/
theorem value_bids_unstable (s : Setting) (slot : s.capacity = 1) (values bids : Fin n → ℚ)
    (i j : Fin n) (two : ∀ m, m = i ∨ m = j) (v w : ℚ) (worth : s.base + s.cost < w)
    (apart : w < v) (vi : values i = v) (bi : bids i = v) (bj : bids j = w) :
    ¬ Stable s values bids := by
  intro stable
  have unfolded : ∃ B : Block n, Best s bids B ∧ Steady s values bids B := stable
  obtain ⟨B, best, steady⟩ := unfolded
  have top : ∀ m, m ≠ i → bids m < bids i := by
    intro m other
    rcases two m with same | same
    · exact absurd same other
    · rw [same, bj, bi]
      exact apart
  have covered : s.base + s.cost < bids i := by
    rw [bi]
    linarith
  have member : i ∈ B.included := top_included s bids i slot covered top B best
  have paid : userUtility values bids B i = values i - bids i := ite_eq_left member
  have under : ∀ m, m ≠ i → bids m < (v + w) / 2 := by
    intro m other
    rcases two m with same | same
    · exact absurd same other
    · rw [same, bj]
      linarith
  have gain := steady_overbid s values bids B slot steady i ((v + w) / 2) (by linarith) under
  rw [paid, vi, bi] at gain
  linarith

/-- A rule gives each user a bid as a function of its own value. With one slot
and two amounts `w < v` above the base fee plus the cost, no pair of rules is
stable at all three of: both users value inclusion at `v`; both at `w`; one at
`v` and the other at `w`. -/
theorem no_rule_at_three_profiles (s : Setting) (slot : s.capacity = 1)
    (rule : Fin n → ℚ → ℚ) (i j : Fin n) (distinct : i ≠ j) (two : ∀ m, m = i ∨ m = j)
    (v w : ℚ) (worth : s.base + s.cost < w) (apart : w < v)
    (high : Stable s (fun _ => v) (fun m => rule m v))
    (low : Stable s (fun _ => w) (fun m => rule m w))
    (values : Fin n → ℚ) (vi : values i = v) (vj : values j = w) :
    ¬ Stable s values (fun m => rule m (values m)) := by
  have upper := equal_values_stable_bids s slot (fun _ => v) (fun m => rule m v) v i j
    distinct two (fun _ => rfl) (by linarith) high
  have lower := equal_values_stable_bids s slot (fun _ => w) (fun m => rule m w) w i j
    distinct two (fun _ => rfl) worth low
  have bi : (fun m => rule m (values m)) i = v := by
    show rule i (values i) = v
    rw [vi]
    exact upper.1
  have bj : (fun m => rule m (values m)) j = w := by
    show rule j (values j) = w
    rw [vj]
    exact lower.2
  exact value_bids_unstable s slot values (fun m => rule m (values m)) i j two v w worth
    apart vi bi bj

/-- Two users' values: the first user's and the second user's. -/
def twoValues (v w : ℚ) : Fin 2 → ℚ := fun m => if m = 0 then v else w

/-- Of two users' values, the first user's is the first. -/
theorem twoValues_zero (v w : ℚ) : twoValues v w 0 = v := by
  show (if (0 : Fin 2) = 0 then v else w) = v
  exact ite_eq_left rfl

/-- Of two users' values, the second user's is the second. -/
theorem twoValues_one (v w : ℚ) : twoValues v w 1 = w := by
  show (if (1 : Fin 2) = 0 then v else w) = w
  exact ite_eq_right (by decide)

/-- No bidding rule for a contested slot. With one slot and two users, whatever
rule each user follows to turn its own value into a bid, there are values, all
above the base fee plus the cost, at which the resulting bids are not stable. -/
theorem no_bidding_rule (s : Setting) (slot : s.capacity = 1) (rule : Fin 2 → ℚ → ℚ) :
    ∃ values : Fin 2 → ℚ, (∀ m, s.base + s.cost < values m) ∧
      ¬ Stable s values (fun m => rule m (values m)) := by
  have two : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
  have distinct : (0 : Fin 2) ≠ 1 := by decide
  by_cases high : Stable s (fun _ : Fin 2 => s.base + s.cost + 2)
      (fun m => rule m (s.base + s.cost + 2))
  · by_cases low : Stable s (fun _ : Fin 2 => s.base + s.cost + 1)
        (fun m => rule m (s.base + s.cost + 1))
    · refine ⟨twoValues (s.base + s.cost + 2) (s.base + s.cost + 1), ?_, ?_⟩
      · intro m
        rcases two m with same | same
        · rw [same, twoValues_zero]
          linarith
        · rw [same, twoValues_one]
          linarith
      · exact no_rule_at_three_profiles s slot rule 0 1 distinct two (s.base + s.cost + 2)
          (s.base + s.cost + 1) (by linarith) (by linarith) high low _
          (twoValues_zero _ _) (twoValues_one _ _)
    · refine ⟨fun _ => s.base + s.cost + 1, ?_, low⟩
      intro m
      show s.base + s.cost < s.base + s.cost + 1
      linarith
  · refine ⟨fun _ => s.base + s.cost + 2, ?_, high⟩
    intro m
    show s.base + s.cost < s.base + s.cost + 2
    linarith

/-- The first-price auction has no bidding rule when two users want one slot:
whatever rule each follows, there are values above the producer's cost at
which the resulting bids are not stable. -/
theorem first_price_no_bidding_rule (cost : ℚ) (cost_nonneg : 0 ≤ cost)
    (rule : Fin 2 → ℚ → ℚ) :
    ∃ values : Fin 2 → ℚ, (∀ m, cost < values m) ∧
      ¬ Stable (firstPrice 1 cost cost_nonneg) values (fun m => rule m (values m)) := by
  obtain ⟨values, above, unstable⟩ :=
    no_bidding_rule (firstPrice 1 cost cost_nonneg) rfl rule
  refine ⟨values, ?_, unstable⟩
  intro m
  have bound := above m
  have threshold : (firstPrice 1 cost cost_nonneg).base + (firstPrice 1 cost cost_nonneg).cost =
      cost := by
    show (0 : ℚ) + cost = cost
    rw [zero_add]
  rw [threshold] at bound
  exact bound

/-- One user changes its bid while the other bids `w`, above the base fee plus
the cost. Some block that is best for the producer leaves the one that changed
with no more than its value less `w`, or nothing if that is negative. -/
theorem reply_to_change (s : Setting) (slot : s.capacity = 1) (values changed : Fin n → ℚ)
    (d e : Fin n) (distinct : d ≠ e) (two : ∀ m, m = d ∨ m = e) (w : ℚ)
    (worth : s.base + s.cost < w) (other : changed e = w) :
    ∃ B' : Block n, Best s changed B' ∧
      userUtility values changed B' d ≤ max (values d - w) 0 := by
  by_cases above : w < changed d
  · have top : changed e ≤ changed d := by
      rw [other]
      exact le_of_lt above
    have best : Best s changed ⟨{d}, 0⟩ :=
      single_best s slot changed d e two (by linarith) top
    have inside : d ∈ (⟨{d}, 0⟩ : Block n).included := Finset.mem_singleton_self d
    have paid : userUtility values changed ⟨{d}, 0⟩ d = values d - changed d :=
      ite_eq_left inside
    refine ⟨⟨{d}, 0⟩, best, ?_⟩
    rw [paid]
    linarith [le_max_left (values d - w) 0]
  · have below : changed d ≤ w := not_lt.mp above
    have covers : s.base + s.cost ≤ changed e := by
      rw [other]
      exact le_of_lt worth
    have top : changed d ≤ changed e := by
      rw [other]
      exact below
    have best : Best s changed ⟨{e}, 0⟩ :=
      single_best s slot changed e d (fun m => (two m).symm) covers top
    have outside : d ∉ (⟨{e}, 0⟩ : Block n).included :=
      fun member => distinct (Finset.mem_singleton.mp member)
    have idle : userUtility values changed ⟨{e}, 0⟩ d = 0 := ite_eq_right outside
    refine ⟨⟨{e}, 0⟩, best, ?_⟩
    rw [idle]
    exact le_max_right _ _

/-- Stable bids exist at every pair of values, but they use both values. With
one slot, if the second user's value `w` is above the base fee plus the cost
and no more than the first user's value, both bidding `w` is stable: the first
user is included and keeps the difference. -/
theorem second_value_stable (s : Setting) (slot : s.capacity = 1) (values bids : Fin n → ℚ)
    (i j : Fin n) (distinct : i ≠ j) (two : ∀ m, m = i ∨ m = j) (w : ℚ)
    (worth : s.base + s.cost < w) (higher : w ≤ values i) (vj : values j = w)
    (bi : bids i = w) (bj : bids j = w) : Stable s values bids := by
  have covers : s.base + s.cost ≤ bids i := by
    rw [bi]
    exact le_of_lt worth
  have best : Best s bids ⟨{i}, 0⟩ :=
    single_best s slot bids i j two covers (le_of_eq (bj.trans bi.symm))
  have inI : i ∈ (⟨{i}, 0⟩ : Block n).included := Finset.mem_singleton_self i
  have outJ : j ∉ (⟨{i}, 0⟩ : Block n).included :=
    fun member => distinct (Finset.mem_singleton.mp member).symm
  have paidI : userUtility values bids ⟨{i}, 0⟩ i = values i - bids i := ite_eq_left inI
  have paidJ : userUtility values bids ⟨{i}, 0⟩ j = 0 := ite_eq_right outJ
  show ∃ B : Block n, Best s bids B ∧ Steady s values bids B
  refine ⟨⟨{i}, 0⟩, best, ?_⟩
  intro d changed agree
  rcases two d with same | same
  · have otherBid : changed j = w := by
      have kept := agree j (by rw [same]; exact distinct.symm)
      rw [kept]
      exact bj
    obtain ⟨B', best', capped⟩ :=
      reply_to_change s slot values changed i j distinct two w worth otherBid
    have fold : max (values i - w) 0 = values i - w := max_eq_left (by linarith)
    rw [fold] at capped
    refine ⟨B', best', ?_⟩
    rw [same, paidI, bi]
    exact capped
  · have otherBid : changed i = w := by
      have kept := agree i (by rw [same]; exact distinct)
      rw [kept]
      exact bi
    obtain ⟨B', best', capped⟩ :=
      reply_to_change s slot values changed j i distinct.symm (fun m => (two m).symm) w worth
        otherBid
    have settled : values j - w ≤ 0 := by
      rw [vj]
      linarith
    have fold : max (values j - w) 0 = 0 := max_eq_right settled
    rw [fold] at capped
    refine ⟨B', best', ?_⟩
    rw [same, paidJ]
    exact capped

end Dovetail.Mechanisms.TransactionFee
