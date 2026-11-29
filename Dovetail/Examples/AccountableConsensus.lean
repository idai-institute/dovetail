import Dovetail.Consensus.Accountable.Arena
import Dovetail.Protocol.Verification
import Mathlib.Data.Fin.VecNotation

/-! Certificate for accountable consensus by chained voting.

The certified model is the public vote board with four validators and a quorum
of three. Validators vote on blocks in numbered epochs; a block with a quorum
of votes is notarized, and a notarized chain that ends in three blocks with
consecutive epochs makes the chain below its newest block final. This is
Streamlet without its leaders. The requirements quantify over every number of
validators and every quorum.

Accountable safety: if two final chains conflict, at least `2q - n` validators
are slashable, each by two votes of its own: two different blocks in one epoch,
or a block in an earlier epoch and a strictly shorter one in a later epoch.
With a quorum of more than two thirds that is more than a third of them.

No false accusation: a validator whose votes are one for each epoch and never
get shorter is not slashable, and in the arena a validator that follows the
honest strategy is never slashable, whatever the others do and however long
the execution.

Safety: if fewer than `2q - n` validators deviate, any two final chains are
one an extension of the other.

The count is attained. In a table of votes for four validators, two equivocate,
two abide, two conflicting chains are final, and exactly the two equivocators
are slashable.

Signatures cannot be forged and a block determines its chain. Nothing is
claimed about progress, about validators who see different parts of the board,
or about what a penalty does to validators who act in their own interest. -/
noncomputable section
namespace Dovetail.Examples.AccountableConsensus
open Consensus.Accountable
set_option maxRecDepth 16384

/-- Two chains of three blocks, in epochs one to three, that differ in every payload. -/
abbrev a1 : Block Bool := [(1, true)]
abbrev a2 : Block Bool := [(2, true), (1, true)]
abbrev a3 : Block Bool := [(3, true), (2, true), (1, true)]
abbrev b1 : Block Bool := [(1, false)]
abbrev b2 : Block Bool := [(2, false), (1, false)]
abbrev b3 : Block Bool := [(3, false), (2, false), (1, false)]

/-- Validators zero and one vote for both chains; validator two votes for the
first and validator three for the second. -/
def table : Fin 4 → Finset (Block Bool) :=
  ![{a1, a2, a3, b1, b2, b3}, {a1, a2, a3, b1, b2, b3}, {a1, a2, a3}, {b1, b2, b3}]

theorem table_a1 : Notarized 3 table a1 := by
  show 3 ≤ (voters table a1).card
  decide +kernel

theorem table_a2 : Notarized 3 table a2 := by
  show 3 ≤ (voters table a2).card
  decide +kernel

theorem table_a3 : Notarized 3 table a3 := by
  show 3 ≤ (voters table a3).card
  decide +kernel

theorem table_b1 : Notarized 3 table b1 := by
  show 3 ≤ (voters table b1).card
  decide +kernel

theorem table_b2 : Notarized 3 table b2 := by
  show 3 ≤ (voters table b2).card
  decide +kernel

theorem table_b3 : Notarized 3 table b3 := by
  show 3 ≤ (voters table b3).card
  decide +kernel

theorem table_first_final : Final 3 table a2 := by
  show ∃ (top mid low : ℕ × Bool) (rest : Block Bool), a2 = mid :: low :: rest ∧
    top.1 = mid.1 + 1 ∧ mid.1 = low.1 + 1 ∧ ChainNotarized 3 table (top :: a2)
  exact ⟨(3, true), (2, true), (1, true), [], rfl, rfl, rfl,
    chainNotarized_cons 3 table (3, true) a2 table_a3
      (chainNotarized_cons 3 table (2, true) a1 table_a2
        (chainNotarized_cons 3 table (1, true) [] table_a1 (chainNotarized_nil 3 table)))⟩

theorem table_second_final : Final 3 table b2 := by
  show ∃ (top mid low : ℕ × Bool) (rest : Block Bool), b2 = mid :: low :: rest ∧
    top.1 = mid.1 + 1 ∧ mid.1 = low.1 + 1 ∧ ChainNotarized 3 table (top :: b2)
  exact ⟨(3, false), (2, false), (1, false), [], rfl, rfl, rfl,
    chainNotarized_cons 3 table (3, false) b2 table_b3
      (chainNotarized_cons 3 table (2, false) b1 table_b2
        (chainNotarized_cons 3 table (1, false) [] table_b1 (chainNotarized_nil 3 table)))⟩

theorem table_conflict : ¬ (a2 <:+ b2) ∧ ¬ (b2 <:+ a2) := by
  refine And.intro ?_ ?_
  · intro whole
    rcases List.suffix_cons_iff.mp whole with same | inner
    · exact absurd same (by decide)
    · rcases List.suffix_cons_iff.mp inner with same | deeper
      · exact absurd same (by decide)
      · exact absurd (List.suffix_nil.mp deeper) (by decide)
  · intro whole
    rcases List.suffix_cons_iff.mp whole with same | inner
    · exact absurd same (by decide)
    · rcases List.suffix_cons_iff.mp inner with same | deeper
      · exact absurd same (by decide)
      · exact absurd (List.suffix_nil.mp deeper) (by decide)

theorem table_zero_slashable : Slashable (chainClock Bool) table 0 :=
  Or.inl ⟨a1, by decide +kernel, b1, by decide +kernel, by decide, rfl⟩

theorem table_one_slashable : Slashable (chainClock Bool) table 1 :=
  Or.inl ⟨a1, by decide +kernel, b1, by decide +kernel, by decide, rfl⟩

theorem table_two_abides : Abides (chainClock Bool) table 2 := by
  refine And.intro ?_ ?_ <;> decide +kernel

theorem table_three_abides : Abides (chainClock Bool) table 3 := by
  refine And.intro ?_ ?_ <;> decide +kernel

abbrev model : Verification.Model 4 := ⟨arena 4 Bool, context 4 Bool false, honest 3 4 Bool,
  "Chained voting on a public board, in the manner of Streamlet without its leaders. Four validators vote on blocks in numbered epochs, one epoch to a round. A block is the chain that ends in it; a vote is a validator's unforgeable signature on a block and shows the block's epoch and length. Every validator reads the whole board. A block with votes from three validators is notarized, and a notarized chain that ends in three blocks with consecutive epochs makes the chain below its newest block final. The honest validator casts one vote in each epoch, for its own payload on top of a longest notarized chain on the board; any other validator may cast any votes. A validator is slashable when two of its own votes are for different blocks of one epoch, or for a block in an earlier epoch and a strictly shorter block in a later epoch. There are no leaders, no stakes and no utilities in this model. Requirements that quantify over the number of validators and the quorum hold for all of them."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"accountability/two-notarized-blocks-share-2q-minus-n-voters",
    ∀ (n : ℕ) (B : Type) [DecidableEq B] (votes : Fin n → Finset B) (q : ℕ) (x y : B),
      Notarized q votes x → Notarized q votes y →
        2 * q ≤ n + (voters votes x ∩ voters votes y).card⟩,
  ⟨"accountability/conflicting-notarized-block-convicts-2q-minus-n-validators",
    ∀ (n : ℕ) (B : Type) [DecidableEq B] (K : Clock B) (votes : Fin n → Finset B) (q : ℕ)
      (b₀ b₁ b₂ c : B), Notarized q votes b₀ → Notarized q votes b₁ → Notarized q votes b₂ →
      Notarized q votes c → K.epoch b₁ = K.epoch b₀ + 1 → K.epoch b₂ = K.epoch b₁ + 1 →
      K.length b₁ = K.length b₀ + 1 → K.length b₂ = K.length b₁ + 1 →
      K.length c = K.length b₁ → c ≠ b₁ →
        ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
          ∀ i ∈ guilty, Slashable K votes i⟩,
  ⟨"accountability/final-chain-is-extended-or-2q-minus-n-validators-are-slashable",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (votes : Fin n → Finset (Block V))
      (c d : Block V), Final q votes c → ChainNotarized q votes d → c.length ≤ d.length →
        c <:+ d ∨ ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
          ∀ i ∈ guilty, Slashable (chainClock V) votes i⟩,
  ⟨"accountability/two-final-chains-agree-or-2q-minus-n-validators-are-slashable",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (votes : Fin n → Finset (Block V))
      (c d : Block V), Final q votes c → Final q votes d →
        c <:+ d ∨ d <:+ c ∨ ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
          ∀ i ∈ guilty, Slashable (chainClock V) votes i⟩,
  ⟨"accountability/more-than-a-third-with-a-quorum-above-two-thirds",
    ∀ (n q g : ℕ), 2 * n < 3 * q → 2 * q ≤ n + g → n < 3 * g⟩,
  ⟨"no-false-accusation/abiding-is-exactly-not-being-slashable",
    ∀ (n : ℕ) (B : Type) [DecidableEq B] (K : Clock B) (votes : Fin n → Finset B)
      (i : Fin n), Abides K votes i ↔ ¬ Slashable K votes i⟩,
  ⟨"no-false-accusation/follower-is-never-slashable-whatever-the-others-do",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ), 1 ≤ q →
      ∀ (θ : (arena n V).Types) (σ : (arena n V).Profile) (i : Fin n),
      σ i = honest q n V i → ∀ (t : ℕ) (h : (arena n V).Hist),
      h ∈ ((arena n V).run θ σ (environment n V) t).support →
        ¬ Slashable (chainClock V) (History.current h).2 i⟩,
  ⟨"safety/final-chains-agree-when-fewer-than-2q-minus-n-deviate",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (votes : Fin n → Finset (Block V))
      (deviators : Finset (Fin n)),
      (∀ i, i ∉ deviators → Abides (chainClock V) votes i) → n + deviators.card < 2 * q →
      ∀ c d : Block V, Final q votes c → Final q votes d → c <:+ d ∨ d <:+ c⟩,
  ⟨"safety/arena-final-chains-agree-when-fewer-than-2q-minus-n-deviate",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ), 1 ≤ q →
      ∀ (θ : (arena n V).Types) (σ : (arena n V).Profile) (deviators : Finset (Fin n)),
      (∀ i, i ∉ deviators → σ i = honest q n V i) → n + deviators.card < 2 * q →
      ∀ (t : ℕ) (h : (arena n V).Hist),
      h ∈ ((arena n V).run θ σ (environment n V) t).support →
      ∀ c d : Block V, Final q (History.current h).2 c → Final q (History.current h).2 d →
        c <:+ d ∨ d <:+ c⟩,
  ⟨"tightness/two-equivocators-of-four-break-safety-and-only-they-are-slashable",
    Final 3 table a2 ∧ Final 3 table b2 ∧ ¬ (a2 <:+ b2) ∧ ¬ (b2 <:+ a2) ∧
      Slashable (chainClock Bool) table 0 ∧ Slashable (chainClock Bool) table 1 ∧
      ¬ Slashable (chainClock Bool) table 2 ∧ ¬ Slashable (chainClock Bool) table 3⟩,
  ⟨"instance/four-validators-conflicting-final-chains-convict-two",
    ∀ (votes : Fin 4 → Finset (Block Bool)) (c d : Block Bool),
      Final 3 votes c → Final 3 votes d →
        c <:+ d ∨ d <:+ c ∨ ∃ guilty : Finset (Fin 4), 2 ≤ guilty.card ∧
          ∀ i ∈ guilty, Slashable (chainClock Bool) votes i⟩]

abbrev bundle : Verification.Bundle 4 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ votes q x y hx hy => common_voters votes q x y hx hy
  · exact fun _ _ _ K votes q b₀ b₁ b₂ c n₀ n₁ n₂ nc e₁ e₂ l₁ l₂ level differ =>
      accountable_block K votes q b₀ b₁ b₂ c n₀ n₁ n₂ nc e₁ e₂ l₁ l₂ level differ
  · exact fun _ _ _ q votes c d final other longer =>
      final_prefix_or_guilty q votes c d final other longer
  · exact fun _ _ _ q votes c d fc fd => final_chains_comparable q votes c d fc fd
  · exact fun n q g quorum many => more_than_a_third (n := n) q g quorum many
  · exact fun _ _ _ K votes i =>
      ⟨abides_not_slashable K votes i, not_slashable_abides K votes i⟩
  · exact fun _ _ _ q pos θ σ i follow t h reached =>
      follower_never_slashable q pos θ σ i follow t h reached
  · exact fun _ _ _ q votes deviators follow few c d fc fd =>
      safe_when_few_deviate q votes deviators follow few c d fc fd
  · exact fun _ _ _ q pos θ σ deviators follow few t h reached c d fc fd =>
      arena_safe q pos θ σ deviators follow few t h reached c d fc fd
  · exact ⟨table_first_final, table_second_final, table_conflict.1, table_conflict.2,
      table_zero_slashable, table_one_slashable,
      abides_not_slashable (chainClock Bool) table 2 table_two_abides,
      abides_not_slashable (chainClock Bool) table 3 table_three_abides⟩
  · intro votes c d fc fd
    rcases final_chains_comparable 3 votes c d fc fd with forward | backward |
      ⟨guilty, many, each⟩
    · exact Or.inl forward
    · exact Or.inr (Or.inl backward)
    · exact Or.inr (Or.inr ⟨guilty, by omega, each⟩)

end Dovetail.Examples.AccountableConsensus
