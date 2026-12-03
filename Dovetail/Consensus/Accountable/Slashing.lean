import Dovetail.Prelude
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! Accountable safety from two conditions on pairs of signed votes.

There are `n` validators. Each has signed votes for some blocks, and a block
has an epoch and a length. A block is notarized when at least `q` validators
have voted for it. Nothing is assumed about which validators misbehave.

A validator is *slashable* when two of its own votes show one of two things:

* *equivocation*: votes for two different blocks of the same epoch;
* *retreat*: a vote for a block in an earlier epoch and a vote for a strictly
  shorter block in a later epoch.

Both can be checked by anyone holding the two votes. They are what the rule of
a chained voting protocol such as Streamlet leaves visible: vote for at most
one block in each epoch, and only for one that extends a longest notarized
chain seen so far. A validator whose votes are one for each epoch and never get
shorter is not slashable.

The results need no bound on the number of faulty validators.

* Two notarized blocks have at least `2q - n` voters in common.
* If three notarized blocks have consecutive epochs and consecutive lengths,
  and a different block of the middle one's length is notarized, then at least
  `2q - n` validators are slashable.
* With `3q > 2n` that is more than a third of the validators.
* If the validators outside a set of fewer than `2q - n` abide, it cannot
  happen. -/
namespace Dovetail.Consensus.Accountable

/-- What a vote shows about its block: the epoch and the length. -/
structure Clock (B : Type) where
  epoch : B → ℕ
  length : B → ℕ

section Votes
variable {n : ℕ} {B : Type} [DecidableEq B]

/-- The validators who have voted for a block. -/
def voters (votes : Fin n → Finset B) (b : B) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b ∈ votes i)

/-- A validator is among the voters for a block exactly when the block is in its record of votes. -/
theorem mem_voters (votes : Fin n → Finset B) (b : B) (i : Fin n) :
    i ∈ voters votes b ↔ b ∈ votes i := by
  show i ∈ Finset.univ.filter (fun i => b ∈ votes i) ↔ b ∈ votes i
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

/-- A block is notarized when at least `q` validators have voted for it. -/
def Notarized (q : ℕ) (votes : Fin n → Finset B) (b : B) : Prop :=
  q ≤ (voters votes b).card

/-- More votes notarize at least as much. -/
theorem notarized_mono (q : ℕ) (votes votes' : Fin n → Finset B)
    (more : ∀ i, votes i ⊆ votes' i) (b : B) (notarized : Notarized q votes b) :
    Notarized q votes' b := by
  have inside : voters votes b ⊆ voters votes' b := by
    intro i member
    exact (mem_voters votes' b i).mpr (more i ((mem_voters votes b i).mp member))
  have bound := Finset.card_le_card inside
  have was : q ≤ (voters votes b).card := notarized
  show q ≤ (voters votes' b).card
  omega

/-- Votes for two different blocks of the same epoch. -/
def Equivocates (K : Clock B) (votes : Fin n → Finset B) (i : Fin n) : Prop :=
  ∃ b ∈ votes i, ∃ b' ∈ votes i, b ≠ b' ∧ K.epoch b = K.epoch b'

/-- A vote in an earlier epoch and a vote for a strictly shorter block in a later one. -/
def Retreats (K : Clock B) (votes : Fin n → Finset B) (i : Fin n) : Prop :=
  ∃ b ∈ votes i, ∃ b' ∈ votes i, K.epoch b < K.epoch b' ∧ K.length b' < K.length b

/-- Two of the validator's own votes convict it. -/
def Slashable (K : Clock B) (votes : Fin n → Finset B) (i : Fin n) : Prop :=
  Equivocates K votes i ∨ Retreats K votes i

/-- One vote for each epoch, and never for a shorter block than before. -/
def Abides (K : Clock B) (votes : Fin n → Finset B) (i : Fin n) : Prop :=
  (∀ b ∈ votes i, ∀ b' ∈ votes i, K.epoch b = K.epoch b' → b = b') ∧
    (∀ b ∈ votes i, ∀ b' ∈ votes i, K.epoch b < K.epoch b' → K.length b ≤ K.length b')

/-- No false accusation: a validator that abides is not slashable. -/
theorem abides_not_slashable (K : Clock B) (votes : Fin n → Finset B) (i : Fin n)
    (abides : Abides K votes i) : ¬ Slashable K votes i := by
  intro slashable
  rcases slashable with ⟨b, hb, b', hb', differ, same⟩ | ⟨b, hb, b', hb', later, shorter⟩
  · exact differ (abides.1 b hb b' hb' same)
  · have kept := abides.2 b hb b' hb' later
    omega

/-- A validator that is not slashable abides: the two conditions are exactly
what abiding rules out. -/
theorem not_slashable_abides (K : Clock B) (votes : Fin n → Finset B) (i : Fin n)
    (clean : ¬ Slashable K votes i) : Abides K votes i := by
  refine ⟨fun b hb b' hb' same => ?_, fun b hb b' hb' later => ?_⟩
  · by_contra differ
    exact clean (Or.inl ⟨b, hb, b', hb', differ, same⟩)
  · by_contra short
    exact clean (Or.inr ⟨b, hb, b', hb', later, by omega⟩)

/-- Two notarized blocks have at least `2q - n` voters in common. -/
theorem common_voters (votes : Fin n → Finset B) (q : ℕ) (x y : B)
    (hx : Notarized q votes x) (hy : Notarized q votes y) :
    2 * q ≤ n + (voters votes x ∩ voters votes y).card := by
  have total := Finset.card_union_add_card_inter (voters votes x) (voters votes y)
  have whole : (voters votes x ∪ voters votes y).card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ _
  rw [Fintype.card_fin] at whole
  have left : q ≤ (voters votes x).card := hx
  have right : q ≤ (voters votes y).card := hy
  omega

/-- If everyone who voted for both of two notarized blocks is slashable, at
least `2q - n` validators are slashable. -/
theorem guilty_of_pair (K : Clock B) (votes : Fin n → Finset B) (q : ℕ) (x y : B)
    (hx : Notarized q votes x) (hy : Notarized q votes y)
    (each : ∀ i, x ∈ votes i → y ∈ votes i → Slashable K votes i) :
    ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧ ∀ i ∈ guilty, Slashable K votes i :=
  ⟨voters votes x ∩ voters votes y, common_voters votes q x y hx hy, fun i member =>
    each i ((mem_voters votes x i).mp (Finset.mem_inter.mp member).1)
      ((mem_voters votes y i).mp (Finset.mem_inter.mp member).2)⟩

/-- One notarized block for each epoch, or evidence: two different notarized
blocks of the same epoch convict at least `2q - n` validators of equivocation. -/
theorem same_epoch_guilty (K : Clock B) (votes : Fin n → Finset B) (q : ℕ) (x y : B)
    (hx : Notarized q votes x) (hy : Notarized q votes y) (differ : x ≠ y)
    (same : K.epoch x = K.epoch y) :
    ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧ ∀ i ∈ guilty, Slashable K votes i :=
  guilty_of_pair K votes q x y hx hy
    (fun _ inX inY => Or.inl ⟨x, inX, y, inY, differ, same⟩)

/-- A notarized block of an earlier epoch and a strictly shorter notarized block
of a later epoch convict at least `2q - n` validators of retreat. -/
theorem retreat_guilty (K : Clock B) (votes : Fin n → Finset B) (q : ℕ) (x y : B)
    (hx : Notarized q votes x) (hy : Notarized q votes y) (later : K.epoch x < K.epoch y)
    (shorter : K.length y < K.length x) :
    ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧ ∀ i ∈ guilty, Slashable K votes i :=
  guilty_of_pair K votes q x y hx hy
    (fun _ inX inY => Or.inr ⟨x, inX, y, inY, later, shorter⟩)

/-- Accountable safety for blocks. If three notarized blocks have consecutive
epochs and consecutive lengths, and a different block of the middle one's
length is notarized, then at least `2q - n` validators are slashable. -/
theorem accountable_block (K : Clock B) (votes : Fin n → Finset B) (q : ℕ) (b₀ b₁ b₂ c : B)
    (n₀ : Notarized q votes b₀) (n₁ : Notarized q votes b₁) (n₂ : Notarized q votes b₂)
    (nc : Notarized q votes c) (e₁ : K.epoch b₁ = K.epoch b₀ + 1)
    (e₂ : K.epoch b₂ = K.epoch b₁ + 1) (l₁ : K.length b₁ = K.length b₀ + 1)
    (l₂ : K.length b₂ = K.length b₁ + 1) (level : K.length c = K.length b₁)
    (differ : c ≠ b₁) :
    ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧ ∀ i ∈ guilty, Slashable K votes i := by
  rcases Nat.lt_trichotomy (K.epoch c) (K.epoch b₁) with before | equal | after
  · rcases Nat.lt_or_ge (K.epoch c) (K.epoch b₀) with early | late
    · exact retreat_guilty K votes q c b₀ nc n₀ early (by omega)
    · have sameEpoch : K.epoch c = K.epoch b₀ := by omega
      have other : c ≠ b₀ := by
        intro same
        rw [same] at level
        omega
      exact same_epoch_guilty K votes q c b₀ nc n₀ other sameEpoch
  · exact same_epoch_guilty K votes q c b₁ nc n₁ differ equal
  · rcases Nat.lt_or_ge (K.epoch b₂) (K.epoch c) with late | early
    · exact retreat_guilty K votes q b₂ c n₂ nc late (by omega)
    · have sameEpoch : K.epoch c = K.epoch b₂ := by omega
      have other : c ≠ b₂ := by
        intro same
        rw [same] at level
        omega
      exact same_epoch_guilty K votes q c b₂ nc n₂ other sameEpoch

/-- With a quorum of more than two thirds, `2q - n` is more than a third. -/
theorem more_than_a_third (q g : ℕ) (quorum : 2 * n < 3 * q) (many : 2 * q ≤ n + g) :
    n < 3 * g := by
  omega

/-- If the validators outside a set of fewer than `2q - n` abide, no `2q - n`
validators are slashable. -/
theorem few_deviators_no_guilty (K : Clock B) (votes : Fin n → Finset B) (q : ℕ)
    (deviators : Finset (Fin n)) (follow : ∀ i, i ∉ deviators → Abides K votes i)
    (few : n + deviators.card < 2 * q) :
    ¬ ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧ ∀ i ∈ guilty, Slashable K votes i := by
  rintro ⟨guilty, many, each⟩
  have inside : guilty ⊆ deviators := by
    intro i member
    by_contra outside
    exact abides_not_slashable K votes i (follow i outside) (each i member)
  have bound := Finset.card_le_card inside
  omega

end Votes
end Dovetail.Consensus.Accountable
