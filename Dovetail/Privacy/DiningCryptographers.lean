import Dovetail.Sampling

/-! Dining cryptographers (Chaum) over an arbitrary finite commutative group and
any number of parties. Every pair of parties shares key material; each party
announces its message masked by its keys; the announcements sum to the sum of
the messages. For uniform keys, the observation of any coalition has the same
law for any two message vectors that agree on the coalition and have the same
total. Keys are given: their generation, secrecy and the transcript's integrity
are premises, and an active party that misreports is outside these results. -/
noncomputable section

namespace Dovetail.Sampling

/-- Relabelling the seeds by a bijection does not change how often an output occurs. -/
theorem count_comp_equiv {Seed Output : Type} [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (σ : Seed ≃ Seed) (f : Seed → Output) (y : Output) :
    count (fun s => f (σ s)) y = count f y := by
  unfold count
  refine Finset.card_bij (fun s _ => σ s) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨Finset.mem_univ _, hs.2⟩
  · intro a _ b _ h
    exact σ.injective h
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨σ.symm t, ?_, σ.apply_symm_apply t⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show y = f (σ (σ.symm t))
    rw [σ.apply_symm_apply]
    exact ht.2

/-- A uniform seed stays uniform under a bijection, so the sampled law is unchanged. -/
theorem law_comp_equiv {Seed Output : Type} [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (σ : Seed ≃ Seed) (f : Seed → Output) :
    law (fun s => f (σ s)) = law f :=
  laws_equal _ _ (count_comp_equiv σ f)

end Dovetail.Sampling

namespace Dovetail.Privacy.DiningCryptographers

/-- Key material on the complete graph. `k i j` is held by parties `i` and `j`:
party `i` adds it to its announcement and party `j` subtracts it. -/
abbrev Keys (ι G : Type) := ι → ι → G

section Protocol
variable {ι G : Type} [Fintype ι] [AddCommGroup G]

/-- The mask of party `i`: the keys it adds minus the keys it subtracts. -/
def pad (k : Keys ι G) (i : ι) : G := (∑ j, k i j) - ∑ j, k j i

/-- The announcement of party `i` holding message `m i`. -/
def announce (m : ι → G) (k : Keys ι G) (i : ι) : G := m i + pad k i

/-- The public result computed from the announcements. -/
def result (a : ι → G) : G := ∑ i, a i

/-- For any key material, the masks of all the parties sum to zero. -/
theorem pad_sum (k : Keys ι G) : ∑ i, pad k i = 0 := by
  show ∑ i, ((∑ j, k i j) - ∑ j, k j i) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  exact sub_self _

/-- Correctness: the result is the sum of the messages, for every key assignment. -/
theorem result_announce (m : ι → G) (k : Keys ι G) : result (announce m k) = ∑ i, m i := by
  show ∑ i, (m i + pad k i) = ∑ i, m i
  rw [Finset.sum_add_distrib, pad_sum, add_zero]

/-- A party's mask under the sum of two sets of keys is the sum of its masks under each. -/
theorem pad_add (k d : Keys ι G) (i : ι) : pad (k + d) i = pad k i + pad d i := by
  show (∑ j, (k + d) i j) - ∑ j, (k + d) j i =
    ((∑ j, k i j) - ∑ j, k j i) + ((∑ j, d i j) - ∑ j, d j i)
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  abel

end Protocol

section Shift
variable {ι G : Type} [DecidableEq ι] [AddCommGroup G]

/-- Key adjustment that moves message differences `δ` onto the keys that the
honest root `r` adds. Keys held by any other party as adder are untouched. -/
def shift (r : ι) (δ : ι → G) : Keys ι G := fun i j => if i = r then -δ j else 0

/-- Adding a fixed adjustment is a bijection on key assignments. -/
def translate (d : Keys ι G) : Keys ι G ≃ Keys ι G where
  toFun k := k + d
  invFun k := k - d
  left_inv k := by simp
  right_inv k := by simp

/-- The keys a coalition `C` holds: those with at least one holder in `C`. -/
def knownKeys (C : Finset ι) (k : Keys ι G) : Keys ι G :=
  fun i j => if i ∈ C ∨ j ∈ C then k i j else 0

/-- The messages a coalition `C` holds: its members' own. -/
def ownMessages (C : Finset ι) (m : ι → G) : ι → G := fun i => if i ∈ C then m i else 0

/-- The adjustment does not touch any key the coalition holds, provided the root
is honest and the adjusted differences vanish on the coalition. -/
theorem knownKeys_shift (C : Finset ι) (k : Keys ι G) (r : ι) (honest : r ∉ C)
    (δ : ι → G) (silent : ∀ i ∈ C, δ i = 0) :
    knownKeys C (k + shift r δ) = knownKeys C k := by
  funext i j
  show (if i ∈ C ∨ j ∈ C then (k + shift r δ) i j else 0) =
    (if i ∈ C ∨ j ∈ C then k i j else 0)
  by_cases known : i ∈ C ∨ j ∈ C
  · have zero : shift r δ i j = 0 := by
      show (if i = r then -δ j else 0) = 0
      by_cases root : i = r
      · rw [ite_eq_left root]
        rcases known with hi | hj
        · subst root
          exact absurd hi honest
        · rw [silent j hj, neg_zero]
      · exact ite_eq_right root
    rw [ite_eq_left known, ite_eq_left known]
    show k i j + shift r δ i j = k i j
    rw [zero, add_zero]
  · rw [ite_eq_right known, ite_eq_right known]

/-- Two message vectors that agree on a coalition give the coalition the same own messages. -/
theorem ownMessages_congr (C : Finset ι) (m m' : ι → G) (agree : ∀ i ∈ C, m i = m' i) :
    ownMessages C m = ownMessages C m' := by
  funext i
  show (if i ∈ C then m i else 0) = (if i ∈ C then m' i else 0)
  by_cases member : i ∈ C
  · rw [ite_eq_left member, ite_eq_left member, agree i member]
  · rw [ite_eq_right member, ite_eq_right member]

end Shift

section Observation
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- For message differences that sum to zero, the keys each party adds under the key adjustment
sum to zero. -/
theorem shift_row (r : ι) (δ : ι → G) (i : ι) (balanced : ∑ j, δ j = 0) :
    ∑ j, shift r δ i j = 0 := by
  by_cases root : i = r
  · have each : ∀ j ∈ Finset.univ, shift r δ i j = -δ j := fun j _ => ite_eq_left root
    rw [Finset.sum_congr rfl each, Finset.sum_neg_distrib, balanced, neg_zero]
  · have each : ∀ j ∈ Finset.univ, shift r δ i j = 0 := fun j _ => ite_eq_right root
    rw [Finset.sum_congr rfl each]
    exact Finset.sum_const_zero

/-- Under the key adjustment, the keys each party subtracts sum to minus that party's message
difference. -/
theorem shift_col (r : ι) (δ : ι → G) (i : ι) : ∑ j, shift r δ j i = -δ i := by
  have single : ∑ j, shift r δ j i = shift r δ r i := by
    refine Finset.sum_eq_single r ?_ ?_
    · intro j _ other
      show (if j = r then -δ i else 0) = 0
      exact ite_eq_right other
    · intro absent
      exact absurd (Finset.mem_univ r) absent
  rw [single]
  show (if r = r then -δ i else 0) = -δ i
  exact ite_eq_left rfl

/-- The adjustment changes each party's mask by exactly its message difference,
when the differences sum to zero. -/
theorem pad_shift (r : ι) (δ : ι → G) (balanced : ∑ j, δ j = 0) (i : ι) :
    pad (shift r δ) i = δ i := by
  show (∑ j, shift r δ i j) - ∑ j, shift r δ j i = δ i
  rw [shift_row r δ i balanced, shift_col r δ i, zero_sub, neg_neg]

/-- With adjusted keys, the other message vector produces the same announcements. -/
theorem announce_shift (m m' : ι → G) (k : Keys ι G) (r : ι)
    (balanced : ∑ i, (m i - m' i) = 0) (i : ι) :
    announce m' (k + shift r (fun j => m j - m' j)) i = announce m k i := by
  show m' i + pad (k + shift r (fun j => m j - m' j)) i = m i + pad k i
  rw [pad_add, pad_shift r (fun j => m j - m' j) balanced i]
  show m' i + (pad k i + (m i - m' i)) = m i + pad k i
  abel

/-- Everything a coalition observes in one run: all announcements, the keys it
holds and its own messages. -/
abbrev View (ι G : Type) := (ι → G) × Keys ι G × (ι → G)

def view (C : Finset ι) (m : ι → G) (k : Keys ι G) : View ι G :=
  (announce m k, knownKeys C k, ownMessages C m)

/-- The key-shift identity: the coalition's whole observation of `m` under keys
`k` equals its observation of `m'` under the adjusted keys. -/
theorem view_shift (C : Finset ι) (m m' : ι → G) (k : Keys ι G) (r : ι) (honest : r ∉ C)
    (agree : ∀ i ∈ C, m i = m' i) (balanced : ∑ i, (m i - m' i) = 0) :
    view C m' (k + shift r (fun j => m j - m' j)) = view C m k := by
  have announcements : announce m' (k + shift r (fun j => m j - m' j)) = announce m k :=
    funext (announce_shift m m' k r balanced)
  have keys : knownKeys C (k + shift r (fun j => m j - m' j)) = knownKeys C k :=
    knownKeys_shift C k r honest (fun j => m j - m' j)
      (fun i member => sub_eq_zero.mpr (agree i member))
  have own : ownMessages C m' = ownMessages C m := (ownMessages_congr C m m' agree).symm
  show (announce m' (k + shift r (fun j => m j - m' j)),
      knownKeys C (k + shift r (fun j => m j - m' j)), ownMessages C m') =
    (announce m k, knownKeys C k, ownMessages C m)
  rw [announcements, keys, own]

/-- Message vectors a coalition cannot tell apart: the same coalition messages
and the same total. -/
def Indistinguishable (C : Finset ι) (m m' : ι → G) : Prop :=
  (∀ i ∈ C, m i = m' i) ∧ ∑ i, m i = ∑ i, m' i

/-- Tightness: one observation already determines the coalition's messages and
the total, so these are exactly what a coalition learns. -/
theorem view_determines (C : Finset ι) (m m' : ι → G) (k k' : Keys ι G)
    (same : view C m k = view C m' k') : Indistinguishable C m m' := by
  have announcements : announce m k = announce m' k' := congrArg Prod.fst same
  have own : ownMessages C m = ownMessages C m' :=
    congrArg (fun v : View ι G => v.2.2) same
  constructor
  · intro i member
    have here : (if i ∈ C then m i else 0) = (if i ∈ C then m' i else 0) := congrFun own i
    rw [ite_eq_left member, ite_eq_left member] at here
    exact here
  · rw [← result_announce m k, ← result_announce m' k', announcements]

/-- Summing over the parties a function that is `g` at one party and zero elsewhere gives `g`. -/
theorem sum_indicator (r : ι) (g : G) : ∑ i, (if i = r then g else 0) = g := by
  have single : ∑ i, (if i = r then g else 0) = (if r = r then g else 0) := by
    refine Finset.sum_eq_single r ?_ ?_
    · intro j _ other
      exact ite_eq_right other
    · intro absent
      exact absurd (Finset.mem_univ r) absent
  rw [single]
  exact ite_eq_left rfl

/-- Non-vacuity: with two honest parties and a nonzero group element there are
distinct message vectors that the coalition cannot tell apart. -/
theorem indistinguishable_witness (C : Finset ι) (r s : ι) (hr : r ∉ C) (hs : s ∉ C)
    (distinct : r ≠ s) (g : G) (nonzero : g ≠ 0) :
    ∃ m m' : ι → G, m ≠ m' ∧ Indistinguishable C m m' := by
  refine ⟨fun i => if i = r then g else 0, fun i => if i = s then g else 0, ?_, ?_, ?_⟩
  · intro equal
    have here : (if r = r then g else 0) = (if r = s then g else 0) := congrFun equal r
    rw [ite_eq_left (rfl : r = r), ite_eq_right distinct] at here
    exact nonzero here
  · intro i member
    have notr : i ≠ r := fun h => hr (h ▸ member)
    have nots : i ≠ s := fun h => hs (h ▸ member)
    show (if i = r then g else 0) = (if i = s then g else 0)
    rw [ite_eq_right notr, ite_eq_right nots]
  · show ∑ i, (if i = r then g else 0) = ∑ i, (if i = s then g else 0)
    rw [sum_indicator r g, sum_indicator s g]

end Observation

section Law
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The law of a coalition's observation when all keys are uniform and independent. -/
def viewLaw (C : Finset ι) (m : ι → G) : PMF (View ι G) := Sampling.law (view C m)

/-- With uniform independent keys, if some party is outside the coalition, any two message
vectors that agree on the coalition and have the same total give the coalition's observation the
same law. -/
theorem viewLaw_eq_of_root (C : Finset ι) (m m' : ι → G) (r : ι) (honest : r ∉ C)
    (agree : ∀ i ∈ C, m i = m' i) (total : ∑ i, m i = ∑ i, m' i) :
    viewLaw C m = viewLaw C m' := by
  have balanced : ∑ i, (m i - m' i) = 0 := by
    rw [Finset.sum_sub_distrib, total, sub_self]
  have relabel : view C m =
      fun k => view C m' (translate (shift r (fun j => m j - m' j)) k) := by
    funext k
    exact (view_shift C m m' k r honest agree balanced).symm
  show Sampling.law (view C m) = Sampling.law (view C m')
  rw [relabel]
  exact Sampling.law_comp_equiv _ (view C m')

/-- Anonymity for every number of parties and every coalition: message vectors
that agree on the coalition and have the same total induce the same law on
everything the coalition observes. -/
theorem anonymity (C : Finset ι) (m m' : ι → G)
    (agree : ∀ i ∈ C, m i = m' i) (total : ∑ i, m i = ∑ i, m' i) :
    viewLaw C m = viewLaw C m' := by
  by_cases outside : ∃ r, r ∉ C
  · obtain ⟨r, honest⟩ := outside
    exact viewLaw_eq_of_root C m m' r honest agree total
  · have same : m = m' := by
      funext i
      by_contra differ
      exact outside ⟨i, fun member => differ (agree i member)⟩
    rw [same]

/-- Anonymity in the library's privacy vocabulary. -/
theorem perfect_privacy (C : Finset ι) :
    Properties.PerfectPrivacy (fun m : ι → G => viewLaw C m) (Indistinguishable C) :=
  fun m m' related => anonymity C m m' related.1 related.2

end Law
end Dovetail.Privacy.DiningCryptographers
