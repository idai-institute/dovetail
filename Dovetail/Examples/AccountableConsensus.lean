import Dovetail.Consensus.Accountable.Evidence
import Dovetail.Consensus.Accountable.Stakes
import Dovetail.Consensus.Accountable.Views
import Dovetail.Consensus.Accountable.Progress
import Dovetail.Consensus.Accountable.Casper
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

Further requirements cover the library's accountability property for the
board, stakes and what a fork costs, validators that see only part of the
votes, progress when a quorum of followers hold one payload, and the two
conditions of Casper's finality gadget in the same frame.

Signatures cannot be forged and a block determines its chain. Leaders, delayed
votes, a game with stakes, and Casper's tree of checkpoints are not modelled. -/
noncomputable section
namespace Dovetail.Examples.AccountableConsensus
open Consensus.Accountable
open scoped BigOperators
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

/-- On the example table with a quorum of three, the chain of the first block of the first chain
is notarized. -/
theorem table_a1 : Notarized 3 table a1 := by
  show 3 ≤ (voters table a1).card
  decide +kernel

/-- On the example table with a quorum of three, the chain of the first two blocks of the first
chain is notarized. -/
theorem table_a2 : Notarized 3 table a2 := by
  show 3 ≤ (voters table a2).card
  decide +kernel

/-- On the example table with a quorum of three, the chain of the three blocks of the first chain
is notarized. -/
theorem table_a3 : Notarized 3 table a3 := by
  show 3 ≤ (voters table a3).card
  decide +kernel

/-- On the example table with a quorum of three, the chain of the first block of the second chain
is notarized. -/
theorem table_b1 : Notarized 3 table b1 := by
  show 3 ≤ (voters table b1).card
  decide +kernel

/-- On the example table with a quorum of three, the chain of the first two blocks of the second
chain is notarized. -/
theorem table_b2 : Notarized 3 table b2 := by
  show 3 ≤ (voters table b2).card
  decide +kernel

/-- On the example table with a quorum of three, the chain of the three blocks of the second
chain is notarized. -/
theorem table_b3 : Notarized 3 table b3 := by
  show 3 ≤ (voters table b3).card
  decide +kernel

/-- On the example table with a quorum of three, the first two blocks of the first chain are
final. -/
theorem table_first_final : Final 3 table a2 := by
  show ∃ (top mid low : ℕ × Bool) (rest : Block Bool), a2 = mid :: low :: rest ∧
    top.1 = mid.1 + 1 ∧ mid.1 = low.1 + 1 ∧ ChainNotarized 3 table (top :: a2)
  exact ⟨(3, true), (2, true), (1, true), [], rfl, rfl, rfl,
    chainNotarized_cons 3 table (3, true) a2 table_a3
      (chainNotarized_cons 3 table (2, true) a1 table_a2
        (chainNotarized_cons 3 table (1, true) [] table_a1 (chainNotarized_nil 3 table)))⟩

/-- On the example table with a quorum of three, the first two blocks of the second chain are
final. -/
theorem table_second_final : Final 3 table b2 := by
  show ∃ (top mid low : ℕ × Bool) (rest : Block Bool), b2 = mid :: low :: rest ∧
    top.1 = mid.1 + 1 ∧ mid.1 = low.1 + 1 ∧ ChainNotarized 3 table (top :: b2)
  exact ⟨(3, false), (2, false), (1, false), [], rfl, rfl, rfl,
    chainNotarized_cons 3 table (3, false) b2 table_b3
      (chainNotarized_cons 3 table (2, false) b1 table_b2
        (chainNotarized_cons 3 table (1, false) [] table_b1 (chainNotarized_nil 3 table)))⟩

/-- The two final chains of the example table conflict: neither extends the other. -/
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

/-- On the example table, validator zero is slashable from its own votes. -/
theorem table_zero_slashable : Slashable (chainClock Bool) table 0 :=
  Or.inl ⟨a1, by decide +kernel, b1, by decide +kernel, by decide, rfl⟩

/-- On the example table, validator one is slashable from its own votes. -/
theorem table_one_slashable : Slashable (chainClock Bool) table 1 :=
  Or.inl ⟨a1, by decide +kernel, b1, by decide +kernel, by decide, rfl⟩

/-- On the example table, validator two abides: one vote for each epoch and never for a shorter
block than before. -/
theorem table_two_abides : Abides (chainClock Bool) table 2 := by
  refine And.intro ?_ ?_ <;> decide +kernel

/-- On the example table, validator three abides: one vote for each epoch and never for a shorter
block than before. -/
theorem table_three_abides : Abides (chainClock Bool) table 3 := by
  refine And.intro ?_ ?_ <;> decide +kernel

abbrev model : Verification.Model 4 := ⟨arena 4 Bool, context 4 Bool false, honest 3 4 Bool,
  "Chained voting on a public board, in the manner of Streamlet without its leaders. Four validators vote on blocks in numbered epochs, one epoch to a round. A block is the chain that ends in it; a vote is a validator's unforgeable signature on a block and shows the block's epoch and length. Every validator reads the whole board. A block with votes from three validators is notarized, and a notarized chain that ends in three blocks with consecutive epochs makes the chain below its newest block final. The honest validator casts one vote in each epoch, for its own payload on top of a longest notarized chain on the board; any other validator may cast any votes. A validator is slashable when two of its own votes are for different blocks of one epoch, or for a block in an earlier epoch and a strictly shorter block in a later epoch. There are no leaders, no stakes and no utilities in this model. Requirements that quantify over the number of validators and the quorum hold for all of them. Requirements named stakes add a stake for each validator, destroyed when the votes convict it; they are statements about tables of votes and about this arena's boards, not about a game with payoffs. Requirements named views are about a validator that had seen only part of the votes when it cast each of its own. The requirement named progress is about this arena when a quorum of followers hold one payload. The requirement named casper is about votes that are links between checkpoints with heights, a different vote from this model's."⟩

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
          ∀ i ∈ guilty, Slashable (chainClock Bool) votes i⟩,
  ⟨"accountability/board-evidence-accuses-only-deviators-and-a-fork-brings-evidence",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ), 1 ≤ q → n < 2 * q →
      Properties.Accountability
        (fun ρ : Trace (Board n V) => {i : Fin n | ¬ Follows q ρ i})
        (fun s : Board n V => onBoard s) accuses (Forked q) (boardRuns n V)⟩,
  ⟨"stakes/follower-never-loses-its-stake",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ), 1 ≤ q →
      ∀ (θ : (arena n V).Types) (σ : (arena n V).Profile) (i : Fin n),
      σ i = honest q n V i → ∀ (t : ℕ) (h : (arena n V).Hist),
      h ∈ ((arena n V).run θ σ (environment n V) t).support →
        i ∉ slashed (chainClock V) (History.current h).2⟩,
  ⟨"stakes/fork-destroys-at-least-2q-minus-n-stakes",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (votes : Fin n → Finset (Block V))
      (stake : Fin n → ℝ) (least : ℝ), (∀ i, least ≤ stake i) → 0 ≤ least →
      ∀ c d : Block V, Final q votes c → Final q votes d → ¬ c <:+ d → ¬ d <:+ c →
        least * (2 * (q : ℝ) - (n : ℝ)) ≤ burned (chainClock V) votes stake⟩,
  ⟨"stakes/fork-costs-the-validators-outside-any-set-2q-minus-n-less-its-size",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (votes : Fin n → Finset (Block V))
      (stake : Fin n → ℝ) (least : ℝ), (∀ i, least ≤ stake i) → 0 ≤ least →
      ∀ c d : Block V, Final q votes c → Final q votes d → ¬ c <:+ d → ¬ d <:+ c →
      ∀ byzantine : Finset (Fin n),
        least * (2 * (q : ℝ) - (n : ℝ) - (byzantine.card : ℝ)) ≤
          ∑ i ∈ slashed (chainClock V) votes \ byzantine, stake i⟩,
  ⟨"stakes/fork-does-not-pay-when-the-gain-is-below-that-cost",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (votes : Fin n → Finset (Block V))
      (stake : Fin n → ℝ) (least : ℝ), (∀ i, least ≤ stake i) → 0 ≤ least →
      ∀ c d : Block V, Final q votes c → Final q votes d → ¬ c <:+ d → ¬ d <:+ c →
      ∀ (byzantine : Finset (Fin n)) (gain : ℝ),
        gain < least * (2 * (q : ℝ) - (n : ℝ) - (byzantine.card : ℝ)) →
        gain - ∑ i ∈ slashed (chainClock V) votes \ byzantine, stake i < 0⟩,
  ⟨"views/validator-that-keeps-the-rule-on-what-it-has-seen-is-not-slashable",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (votes : Fin n → Finset (Block V))
      (i : Fin n) (view : Block V → Fin n → Finset (Block V)),
      LocalRule q votes i view → ¬ Slashable (chainClock V) votes i⟩,
  ⟨"views/evidence-on-part-of-the-votes-is-evidence-on-all",
    ∀ (n : ℕ) (B : Type) [DecidableEq B] (K : Clock B) (seen votes : Fin n → Finset B),
      (∀ j, seen j ⊆ votes j) → ∀ i : Fin n, Slashable K seen i → Slashable K votes i⟩,
  ⟨"views/two-conflicting-certificates-carry-the-evidence",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ) (seen votes : Fin n → Finset (Block V)),
      (∀ j, seen j ⊆ votes j) → ∀ c d : Block V, Final q seen c → Final q seen d →
        c <:+ d ∨ d <:+ c ∨ ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
          ∀ i ∈ guilty, Slashable (chainClock V) seen i ∧ Slashable (chainClock V) votes i⟩,
  ⟨"progress/quorum-of-followers-with-one-payload-makes-a-block-final-every-round",
    ∀ (n : ℕ) (V : Type) [DecidableEq V] (q : ℕ), 1 ≤ q → n < 2 * q →
      ∀ H : Finset (Fin n), q ≤ H.card →
      ∀ (p : V) (θ : (arena n V).Types) (σ : (arena n V).Profile),
      (∀ i ∈ H, σ i = honest q n V i) → (∀ i ∈ H, θ i = p) →
      ∀ (k : ℕ) (h : (arena n V).Hist),
      h ∈ ((arena n V).run θ σ (environment n V) (k + 3)).support →
        Final q (History.current h).2 (ladder p (k + 2))⟩,
  ⟨"casper/justified-checkpoint-is-lower-than-a-finalized-one-or-through-it-or-evidence",
    ∀ (n : ℕ) (C : Type) [DecidableEq C] (height : C → ℕ) (q : ℕ)
      (votes : Fin n → Finset (C × C)) (r a a' : C), Reaches height q votes r a →
      Notarized q votes (a, a') → height a' = height a + 1 →
      ∀ b : C, Reaches height q votes r b →
        (∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
            ∀ i ∈ guilty, CasperSlashable height votes i) ∨
          height b < height a ∨ Reaches height q votes a b⟩,
  ⟨"instance/four-validators-three-followers-make-a-block-final-every-round",
    ∀ H : Finset (Fin 4), 3 ≤ H.card →
      ∀ (p : Bool) (θ : (arena 4 Bool).Types) (σ : (arena 4 Bool).Profile),
      (∀ i ∈ H, σ i = honest 3 4 Bool i) → (∀ i ∈ H, θ i = p) →
      ∀ (k : ℕ) (h : (arena 4 Bool).Hist),
      h ∈ ((arena 4 Bool).run θ σ (environment 4 Bool) (k + 3)).support →
        Final 3 (History.current h).2 (ladder p (k + 2))⟩]

abbrev bundle : Verification.Bundle 4 := ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

/-- Every named requirement of the accountable consensus bundle holds for its model. -/
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact fun _ _ _ q pos majority => board_accountability q pos majority
  · exact fun _ _ _ q pos θ σ i follow t h reached =>
      follower_keeps_stake q pos θ σ i follow t h reached
  · exact fun _ _ _ q votes stake least each nonneg c d fc fd forward backward =>
      fork_burns q votes stake least each nonneg c d fc fd forward backward
  · exact fun _ _ _ q votes stake least each nonneg c d fc fd forward backward byzantine =>
      fork_costs q votes stake least each nonneg c d fc fd forward backward byzantine
  · exact fun _ _ _ q votes stake least each nonneg c d fc fd forward backward byzantine
        gain small =>
      fork_does_not_pay q votes stake least each nonneg c d fc fd forward backward byzantine
        gain small
  · exact fun _ _ _ q votes i view rule => local_rule_not_slashable q votes i view rule
  · exact fun _ _ _ K seen votes part i slashable =>
      slashable_mono K seen votes part i slashable
  · exact fun _ _ _ q seen votes part c d fc fd =>
      certificates_carry_evidence q seen votes part c d fc fd
  · exact fun _ _ _ q pos majority H enough p θ σ follow common k h reached =>
      followers_finalize q pos majority H enough p θ σ follow common k h reached
  · exact fun _ _ _ height q votes r a a' justified finalizing child b other =>
      casper_accountable height q votes r a a' justified finalizing child b other
  · exact fun H enough p θ σ follow common k h reached =>
      followers_finalize 3 (by omega) (by omega) H enough p θ σ follow common k h reached

end Dovetail.Examples.AccountableConsensus
