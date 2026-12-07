import Dovetail.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Reconstruction by shareholders that act in their own interest.

Shares are authenticated, so a shareholder either sends its share or withholds
it, and a false value counts as withholding. All move at once. A shareholder
has its own share, so it learns the secret when at least `d` of the others
send. It gains from learning the secret and loses a penalty for each of the
others that learns it: it prefers to learn, and prefers that fewer others do.

* Withholding is at least as good as sending, whatever the others do. A
  shareholder's own learning does not depend on what it does, and withholding
  can only reduce what the others learn.
* Sending is nonetheless stable when there is room. If a set of shareholders
  does anything at all and the rest send, and the set leaves at least `d + 1`
  senders, then everyone still learns and every payoff is what it would be if
  all sent. So no group of that size gains by deviating together and no group
  of that size harms the rest, whether its members act from interest or
  arbitrarily: with `k` of the first kind and `t` of the second this is
  `k + t + d + 1 ≤ n`.
* At the edge it fails. If a set withholds and leaves exactly `d` senders, its
  members learn and the senders do not. Each member is strictly better off
  than if all had sent, whenever the penalty is positive and `d ≥ 1`; each
  sender is strictly worse off, whenever learning is worth more than the
  penalties.
* With a threshold of all `n`, this is one shareholder withholding alone, and
  it earns the whole gain. Suppose a round counts only with probability `α`,
  and a shareholder that withholds in a round that does not count is shut out
  and earns nothing. Then following is at least as good as withholding exactly
  when `α ≤ 1 - penalty * (n - 1) / gain`.

Following shareholders are the altruistic kind, the arbitrary ones Byzantine
and the interested ones rational. The count is worked out here and is not
taken from the literature.

The last statement is the comparison on which randomised reconstruction rests.
It is not Halpern and Teague's protocol, which was read only in part: rounds,
a dealer that reissues shares, and what a shut-out shareholder can still do
are not modelled. These are statements about payoffs as functions of who
sends, not about the arena of the scheme. -/
noncomputable section
namespace Dovetail.Privacy.SecretSharing
open scoped BigOperators

variable {n : ℕ}

/-- How many shareholders send. -/
def sentCount (sent : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun j => sent j = true)).card

/-- How many of the shareholders other than `i` send. -/
def othersSent (sent : Fin n → Bool) (i : Fin n) : ℕ :=
  ((Finset.univ.erase i).filter (fun j => sent j = true)).card

/-- The others that learn the secret: those for whom at least `d` others send. -/
def othersLearning (d : ℕ) (sent : Fin n → Bool) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).filter (fun j => d ≤ othersSent sent j)

/-- A shareholder's payoff: the gain if it learns the secret, less a penalty for
each of the others that learns it. -/
def sharerUtility (d : ℕ) (gain penalty : ℝ) (sent : Fin n → Bool) (i : Fin n) : ℝ :=
  (if d ≤ othersSent sent i then gain else 0) -
    penalty * ((othersLearning d sent i).card : ℝ)

/-- For any shareholder, the number of shareholders that send is the number of the others that
send, plus one if it sends itself. -/
theorem sent_split (sent : Fin n → Bool) (i : Fin n) :
    sentCount sent = othersSent sent i + (if sent i = true then 1 else 0) := by
  show (Finset.univ.filter (fun j => sent j = true)).card =
    ((Finset.univ.erase i).filter (fun j => sent j = true)).card +
      (if sent i = true then 1 else 0)
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase Finset.univ (fun j => if sent j = true then 1 else 0)
      (Finset.mem_univ i)]
  exact add_comm _ _

/-- What the others send does not depend on a shareholder's own choice. -/
theorem others_same (sent sent' : Fin n → Bool) (i : Fin n)
    (same : ∀ j, j ≠ i → sent j = sent' j) : othersSent sent i = othersSent sent' i := by
  have equal : (Finset.univ.erase i).filter (fun j => sent j = true) =
      (Finset.univ.erase i).filter (fun j => sent' j = true) :=
    Finset.filter_congr (fun j member => by rw [same j (Finset.ne_of_mem_erase member)])
  show ((Finset.univ.erase i).filter (fun j => sent j = true)).card =
    ((Finset.univ.erase i).filter (fun j => sent' j = true)).card
  rw [equal]

/-- Fewer senders give every shareholder fewer shares. -/
theorem others_mono (sent sent' : Fin n → Bool) (j : Fin n)
    (fewer : ∀ k, sent' k = true → sent k = true) :
    othersSent sent' j ≤ othersSent sent j := by
  show ((Finset.univ.erase j).filter (fun k => sent' k = true)).card ≤
    ((Finset.univ.erase j).filter (fun k => sent k = true)).card
  exact Finset.card_le_card (fun k member => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp member).1, fewer k (Finset.mem_filter.mp member).2⟩)

/-- Withholding is at least as good as sending, whatever the others do. -/
theorem withholding_dominant (d : ℕ) (gain penalty : ℝ) (nonneg : 0 ≤ penalty)
    (sent : Fin n → Bool) (i : Fin n) :
    sharerUtility d gain penalty sent i ≤
      sharerUtility d gain penalty (Function.update sent i false) i := by
  have own : othersSent (Function.update sent i false) i = othersSent sent i :=
    others_same (Function.update sent i false) sent i
      (fun j other => Function.update_of_ne other false sent)
  have fewer : ∀ k, Function.update sent i false k = true → sent k = true := by
    intro k sends
    by_cases here : k = i
    · have off : Function.update sent i false k = false := by
        rw [here]
        exact Function.update_self i false sent
      exact absurd (off.symm.trans sends) Bool.false_ne_true
    · have kept : Function.update sent i false k = sent k :=
        Function.update_of_ne here false sent
      exact kept.symm.trans sends
  have shrink : othersLearning d (Function.update sent i false) i ⊆
      othersLearning d sent i := by
    intro j member
    have inside : j ∈ (Finset.univ.erase i).filter
        (fun j => d ≤ othersSent (Function.update sent i false) j) := member
    have both := Finset.mem_filter.mp inside
    have still : j ∈ (Finset.univ.erase i).filter (fun j => d ≤ othersSent sent j) :=
      Finset.mem_filter.mpr ⟨both.1,
        both.2.trans (others_mono sent (Function.update sent i false) j fewer)⟩
    exact still
  have count : ((othersLearning d (Function.update sent i false) i).card : ℝ) ≤
      ((othersLearning d sent i).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card shrink)
  have scaled := mul_le_mul_of_nonneg_left count nonneg
  show (if d ≤ othersSent sent i then gain else 0) -
      penalty * ((othersLearning d sent i).card : ℝ) ≤
    (if d ≤ othersSent (Function.update sent i false) i then gain else 0) -
      penalty * ((othersLearning d (Function.update sent i false) i).card : ℝ)
  rw [own]
  linarith

/-- If everyone outside a set sends and the set leaves at least `d + 1`
shareholders, then every shareholder has at least `d` others that send. -/
theorem enough_senders (d : ℕ) (D : Finset (Fin n)) (room : D.card + d + 1 ≤ n)
    (sent : Fin n → Bool) (follow : ∀ j, j ∉ D → sent j = true) (j : Fin n) :
    d ≤ othersSent sent j := by
  have parts := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun k => sent k = true)
  have silent : Finset.univ.filter (fun k : Fin n => ¬ sent k = true) ⊆ D := by
    intro k member
    by_contra outside
    exact (Finset.mem_filter.mp member).2 (follow k outside)
  have few := Finset.card_le_card silent
  rw [Finset.card_univ, Fintype.card_fin] at parts
  have total : sentCount sent +
      (Finset.univ.filter (fun k : Fin n => ¬ sent k = true)).card = n := parts
  have split := sent_split sent j
  have atMost : (if sent j = true then 1 else 0) ≤ 1 := by
    by_cases sends : sent j = true
    · exact le_of_eq (ite_eq_left sends)
    · have off : (if sent j = true then 1 else 0) = 0 := ite_eq_right sends
      exact le_of_eq_of_le off (Nat.zero_le 1)
  omega

/-- When every shareholder learns, each earns the gain less a penalty for each
of the others. -/
theorem all_learn_utility (d : ℕ) (gain penalty : ℝ) (sent : Fin n → Bool) (i : Fin n)
    (all : ∀ j, d ≤ othersSent sent j) :
    sharerUtility d gain penalty sent i = gain - penalty * ((n - 1 : ℕ) : ℝ) := by
  have mine : (if d ≤ othersSent sent i then gain else 0) = gain := ite_eq_left (all i)
  have everyone : othersLearning d sent i = Finset.univ.erase i :=
    Finset.filter_true_of_mem (fun j _ => all j)
  have count : (othersLearning d sent i).card = n - 1 := by
    rw [everyone, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  show (if d ≤ othersSent sent i then gain else 0) -
    penalty * ((othersLearning d sent i).card : ℝ) = gain - penalty * ((n - 1 : ℕ) : ℝ)
  rw [mine, count]

/-- When all send and the threshold is at most the number of shareholders, each
earns the gain less a penalty for each of the others. -/
theorem all_send_utility (d : ℕ) (gain penalty : ℝ) (room : d + 1 ≤ n) (i : Fin n) :
    sharerUtility d gain penalty (fun _ : Fin n => true) i =
      gain - penalty * ((n - 1 : ℕ) : ℝ) := by
  have empty : (∅ : Finset (Fin n)).card + d + 1 ≤ n := by
    rw [Finset.card_empty]
    omega
  exact all_learn_utility d gain penalty (fun _ => true) i
    (enough_senders d ∅ empty (fun _ => true) (fun _ _ => rfl))

/-- Sending is stable when there is room. If the shareholders outside a set
send and the set leaves at least `d + 1` of them, every payoff is what it would
be if all sent, whatever the set does. -/
theorem sending_robust (d : ℕ) (gain penalty : ℝ) (D : Finset (Fin n))
    (room : D.card + d + 1 ≤ n) (sent : Fin n → Bool) (follow : ∀ j, j ∉ D → sent j = true)
    (i : Fin n) :
    sharerUtility d gain penalty sent i =
      sharerUtility d gain penalty (fun _ : Fin n => true) i := by
  have deviated := all_learn_utility d gain penalty sent i
    (enough_senders d D room sent follow)
  have plain := all_send_utility d gain penalty (by omega) i
  exact deviated.trans plain.symm

/-- The shareholders in the set withhold and the rest send. -/
def withhold (D : Finset (Fin n)) : Fin n → Bool := fun j => decide (j ∉ D)

/-- A shareholder outside the withholding set sends. -/
theorem withhold_out (D : Finset (Fin n)) (j : Fin n) (outside : j ∉ D) :
    withhold D j = true := decide_eq_true outside

/-- A shareholder in the withholding set does not send. -/
theorem withhold_in (D : Finset (Fin n)) (j : Fin n) (member : j ∈ D) :
    withhold D j = false := decide_eq_false (fun outside => outside member)

/-- The shareholders that send and the shareholders in the withholding set together number all of
them. -/
theorem withhold_count (D : Finset (Fin n)) : sentCount (withhold D) + D.card = n := by
  have parts := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun k => withhold D k = true)
  have silent : Finset.univ.filter (fun k : Fin n => ¬ withhold D k = true) = D := by
    ext k
    constructor
    · intro member
      by_contra outside
      exact (Finset.mem_filter.mp member).2 (withhold_out D k outside)
    · intro member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        fun sends => Bool.false_ne_true ((withhold_in D k member).symm.trans sends)⟩
  rw [silent, Finset.card_univ, Fintype.card_fin] at parts
  exact parts

/-- At the edge, a shareholder that withholds learns the secret. -/
theorem edge_member_learns (d : ℕ) (D : Finset (Fin n)) (edge : D.card + d = n) (i : Fin n)
    (member : i ∈ D) : d ≤ othersSent (withhold D) i := by
  have count := withhold_count D
  have split := sent_split (withhold D) i
  have off : (if withhold D i = true then 1 else 0) = 0 :=
    ite_eq_right (fun sends => Bool.false_ne_true ((withhold_in D i member).symm.trans sends))
  omega

/-- At the edge, a shareholder that sends does not learn the secret. -/
theorem edge_sender_misses (d : ℕ) (D : Finset (Fin n)) (edge : D.card + d = n) (j : Fin n)
    (outside : j ∉ D) : ¬ d ≤ othersSent (withhold D) j := by
  have count := withhold_count D
  have split := sent_split (withhold D) j
  have asOne : (if withhold D j = true then 1 else 0) = 1 :=
    ite_eq_left (withhold_out D j outside)
  omega

/-- At the edge, the others that learn are the other withholders. -/
theorem edge_learners (d : ℕ) (D : Finset (Fin n)) (edge : D.card + d = n) (i : Fin n) :
    othersLearning d (withhold D) i = D.erase i := by
  ext j
  constructor
  · intro member
    have inside : j ∈ (Finset.univ.erase i).filter
        (fun j => d ≤ othersSent (withhold D) j) := member
    have both := Finset.mem_filter.mp inside
    have inD : j ∈ D := by
      by_contra outside
      exact edge_sender_misses d D edge j outside both.2
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase both.1, inD⟩
  · intro member
    have parts := Finset.mem_erase.mp member
    have inside : j ∈ (Finset.univ.erase i).filter
        (fun j => d ≤ othersSent (withhold D) j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨parts.1, Finset.mem_univ j⟩,
        edge_member_learns d D edge j parts.2⟩
    exact inside

/-- At the edge, a withholder earns the gain less a penalty for each of the
other withholders. -/
theorem edge_member_utility (d : ℕ) (gain penalty : ℝ) (D : Finset (Fin n))
    (edge : D.card + d = n) (i : Fin n) (member : i ∈ D) :
    sharerUtility d gain penalty (withhold D) i =
      gain - penalty * ((D.card - 1 : ℕ) : ℝ) := by
  have mine : (if d ≤ othersSent (withhold D) i then gain else 0) = gain :=
    ite_eq_left (edge_member_learns d D edge i member)
  have count : (othersLearning d (withhold D) i).card = D.card - 1 := by
    rw [edge_learners d D edge i, Finset.card_erase_of_mem member]
  show (if d ≤ othersSent (withhold D) i then gain else 0) -
    penalty * ((othersLearning d (withhold D) i).card : ℝ) =
      gain - penalty * ((D.card - 1 : ℕ) : ℝ)
  rw [mine, count]

/-- Sending fails at the edge. A set that withholds and leaves exactly `d`
senders makes each of its members strictly better off than if all had sent. -/
theorem edge_member_gains (d : ℕ) (gain penalty : ℝ) (D : Finset (Fin n))
    (edge : D.card + d = n) (i : Fin n) (member : i ∈ D) (positive : 0 < penalty)
    (real : 1 ≤ d) :
    sharerUtility d gain penalty (fun _ : Fin n => true) i <
      sharerUtility d gain penalty (withhold D) i := by
  have inhabited : 0 < D.card := Finset.card_pos.mpr ⟨i, member⟩
  have all := all_send_utility d gain penalty (by omega) i
  have mine := edge_member_utility d gain penalty D edge i member
  have natural : D.card - 1 + 1 ≤ n - 1 := by omega
  have fewer : ((D.card - 1 : ℕ) : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast natural
  have scaled := mul_le_mul_of_nonneg_left fewer positive.le
  rw [all, mine]
  linarith

/-- At the edge the senders pay for it: each is strictly worse off than if all
had sent, whenever learning is worth more than the penalties. -/
theorem edge_sender_loses (d : ℕ) (gain penalty : ℝ) (D : Finset (Fin n))
    (edge : D.card + d = n) (j : Fin n) (outside : j ∉ D) (nonneg : 0 ≤ penalty)
    (room : d + 1 ≤ n) (matters : penalty * ((n - 1 : ℕ) : ℝ) < gain) :
    sharerUtility d gain penalty (withhold D) j <
      sharerUtility d gain penalty (fun _ : Fin n => true) j := by
  have missed : (if d ≤ othersSent (withhold D) j then gain else 0) = 0 :=
    ite_eq_right (edge_sender_misses d D edge j outside)
  have counted : (0 : ℝ) ≤ ((othersLearning d (withhold D) j).card : ℝ) := Nat.cast_nonneg _
  have paid := mul_nonneg nonneg counted
  have low : sharerUtility d gain penalty (withhold D) j ≤ 0 := by
    show (if d ≤ othersSent (withhold D) j then gain else 0) -
      penalty * ((othersLearning d (withhold D) j).card : ℝ) ≤ 0
    rw [missed]
    linarith
  have all := all_send_utility d gain penalty room j
  rw [all]
  linarith

/-- With a threshold of all the shareholders, one that withholds alone earns
the whole gain. -/
theorem lone_withholder (d : ℕ) (gain penalty : ℝ) (full : d + 1 = n) (i : Fin n) :
    sharerUtility d gain penalty (withhold {i}) i = gain := by
  have single : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  have edge : ({i} : Finset (Fin n)).card + d = n := by omega
  have raw := edge_member_utility d gain penalty {i} edge i (Finset.mem_singleton_self i)
  have alone : ({i} : Finset (Fin n)).card - 1 = 0 := by omega
  rw [alone, Nat.cast_zero, mul_zero, sub_zero] at raw
  exact raw

/-- The value of withholding in a round that counts with probability `α`: the
payoff of withholding alone if the round counts, and that of being shut out if
it does not. -/
def trialValue (α alone shut : ℝ) : ℝ := α * alone + (1 - α) * shut

/-- With a threshold of all the shareholders, and a shareholder that is shut
out earning nothing, following is at least as good as withholding exactly when
the round counts with probability at most `1 - penalty * (n - 1) / gain`. -/
theorem trial_follow_iff (d : ℕ) (gain penalty : ℝ) (full : d + 1 = n) (i : Fin n) (α : ℝ)
    (worth : 0 < gain) :
    trialValue α (sharerUtility d gain penalty (withhold {i}) i) 0 ≤
        sharerUtility d gain penalty (fun _ : Fin n => true) i ↔
      α ≤ 1 - penalty * ((n - 1 : ℕ) : ℝ) / gain := by
  have alone := lone_withholder d gain penalty full i
  have all := all_send_utility d gain penalty (le_of_eq full) i
  have form : (gain - penalty * ((n - 1 : ℕ) : ℝ)) / gain =
      1 - penalty * ((n - 1 : ℕ) : ℝ) / gain := by
    rw [sub_div, div_self worth.ne']
  have value : trialValue α (sharerUtility d gain penalty (withhold {i}) i) 0 = α * gain := by
    show α * sharerUtility d gain penalty (withhold {i}) i + (1 - α) * 0 = α * gain
    rw [alone, mul_zero, add_zero]
  rw [value, all, ← form, le_div_iff₀ worth]

end Dovetail.Privacy.SecretSharing
