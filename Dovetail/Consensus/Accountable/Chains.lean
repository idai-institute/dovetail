import Dovetail.Consensus.Accountable.Slashing
import Mathlib.Data.List.Infix

/-! Accountable safety for chains.

A block is identified with the chain that ends in it: a list of entries, newest
first, each an epoch and a payload. The empty list is the genesis block. A
block's length is the length of the list and its epoch is that of its newest
entry. This is the idealisation that a block determines its ancestors.

A chain is notarized when every block on it other than genesis is notarized. If
a notarized chain ends in three blocks with consecutive epochs, the chain
without its newest block is final. This is Streamlet's rule, with the three
blocks required to be blocks other than genesis.

* If a chain is final and another notarized chain is at least as long and does
  not extend it, at least `2q - n` validators are slashable.
* Any two final chains are one an extension of the other, or at least `2q - n`
  validators are slashable.
* If the validators outside a set of fewer than `2q - n` abide, any two final
  chains are one an extension of the other. With a quorum of two thirds this is
  Streamlet's consistency theorem. -/
namespace Dovetail.Consensus.Accountable

/-- A block: the chain that ends in it, newest entry first. -/
abbrev Block (V : Type) := List (ℕ × V)

/-- The epoch of a block: that of its newest entry, and zero for genesis. -/
def epochOf {V : Type} : Block V → ℕ
  | [] => 0
  | entry :: _ => entry.1

/-- What a vote for a chain shows: its epoch and its length. -/
def chainClock (V : Type) : Clock (Block V) := ⟨epochOf, List.length⟩

section Chains
variable {n : ℕ} {V : Type} [DecidableEq V]

/-- Every block on the chain other than genesis is notarized. -/
def ChainNotarized (q : ℕ) (votes : Fin n → Finset (Block V)) (c : Block V) : Prop :=
  ∀ s : Block V, s <:+ c → s ≠ [] → Notarized q votes s

/-- The chain is followed, in a notarized chain, by one more block, and its own
two newest blocks and that one have consecutive epochs. -/
def Final (q : ℕ) (votes : Fin n → Finset (Block V)) (c : Block V) : Prop :=
  ∃ (top mid low : ℕ × V) (rest : Block V), c = mid :: low :: rest ∧
    top.1 = mid.1 + 1 ∧ mid.1 = low.1 + 1 ∧ ChainNotarized q votes (top :: c)

/-- The genesis chain is a notarized chain, for every quorum and record of votes. -/
theorem chainNotarized_nil (q : ℕ) (votes : Fin n → Finset (Block V)) :
    ChainNotarized q votes ([] : Block V) := by
  intro s suffix nonempty
  exact absurd (List.suffix_nil.mp suffix) nonempty

/-- A notarized block on top of a notarized chain makes a notarized chain. -/
theorem chainNotarized_cons (q : ℕ) (votes : Fin n → Finset (Block V)) (entry : ℕ × V)
    (c : Block V) (here : Notarized q votes (entry :: c)) (below : ChainNotarized q votes c) :
    ChainNotarized q votes (entry :: c) := by
  intro s suffix nonempty
  rcases List.suffix_cons_iff.mp suffix with whole | inner
  · rw [whole]
    exact here
  · exact below s inner nonempty

/-- Every chain that a notarized chain extends is itself a notarized chain. -/
theorem chainNotarized_suffix (q : ℕ) (votes : Fin n → Finset (Block V)) (c d : Block V)
    (suffix : c <:+ d) (notarized : ChainNotarized q votes d) : ChainNotarized q votes c :=
  fun s inner nonempty => notarized s (inner.trans suffix) nonempty

/-- More votes keep a notarized chain notarized. -/
theorem chainNotarized_mono (q : ℕ) (votes votes' : Fin n → Finset (Block V))
    (more : ∀ i, votes i ⊆ votes' i) (c : Block V) (notarized : ChainNotarized q votes c) :
    ChainNotarized q votes' c :=
  fun s suffix nonempty => notarized_mono q votes votes' more s (notarized s suffix nonempty)

/-- A final chain is a notarized chain. -/
theorem final_notarized (q : ℕ) (votes : Fin n → Finset (Block V)) (c : Block V)
    (final : Final q votes c) : ChainNotarized q votes c := by
  obtain ⟨top, mid, low, rest, _, _, _, whole⟩ := final
  exact chainNotarized_suffix q votes c (top :: c) (List.suffix_cons top c) whole

/-- Accountable safety for chains. If a chain is final and another notarized
chain is at least as long and does not extend it, at least `2q - n` validators
are slashable. -/
theorem final_prefix_or_guilty (q : ℕ) (votes : Fin n → Finset (Block V)) (c d : Block V)
    (final : Final q votes c) (other : ChainNotarized q votes d)
    (longer : c.length ≤ d.length) :
    c <:+ d ∨ ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
      ∀ i ∈ guilty, Slashable (chainClock V) votes i := by
  obtain ⟨top, mid, low, rest, shape, e₂, e₁, whole⟩ := final
  have cut : d.drop (d.length - c.length) <:+ d := List.drop_suffix _ _
  have size : (d.drop (d.length - c.length)).length = c.length := by
    rw [List.length_drop]
    omega
  by_cases same : d.drop (d.length - c.length) = c
  · left
    rw [same] at cut
    exact cut
  · right
    have clen : c.length = rest.length + 2 := by
      rw [shape] <;> rfl
    have nonempty : d.drop (d.length - c.length) ≠ [] := by
      intro empty
      rw [empty] at size
      have zero : ([] : Block V).length = 0 := rfl
      omega
    have n₀ : Notarized q votes (low :: rest) := by
      refine whole (low :: rest) ?_ (List.cons_ne_nil _ _)
      rw [shape]
      exact (List.suffix_cons mid (low :: rest)).trans
        (List.suffix_cons top (mid :: low :: rest))
    have n₁ : Notarized q votes c := by
      refine whole c (List.suffix_cons top c) ?_
      rw [shape]
      exact List.cons_ne_nil _ _
    have n₂ : Notarized q votes (top :: c) :=
      whole (top :: c) (List.suffix_refl _) (List.cons_ne_nil _ _)
    have nc : Notarized q votes (d.drop (d.length - c.length)) := other _ cut nonempty
    have ep₁ : (chainClock V).epoch c = (chainClock V).epoch (low :: rest) + 1 := by
      rw [shape]
      exact e₁
    have ep₂ : (chainClock V).epoch (top :: c) = (chainClock V).epoch c + 1 := by
      rw [shape]
      exact e₂
    have ln₁ : (chainClock V).length c = (chainClock V).length (low :: rest) + 1 := by
      rw [shape] <;> rfl
    have ln₂ : (chainClock V).length (top :: c) = (chainClock V).length c + 1 := rfl
    exact accountable_block (chainClock V) votes q (low :: rest) c (top :: c)
      (d.drop (d.length - c.length)) n₀ n₁ n₂ nc ep₁ ep₂ ln₁ ln₂ size same

/-- Any two final chains are one an extension of the other, or at least
`2q - n` validators are slashable. -/
theorem final_chains_comparable (q : ℕ) (votes : Fin n → Finset (Block V)) (c d : Block V)
    (fc : Final q votes c) (fd : Final q votes d) :
    c <:+ d ∨ d <:+ c ∨ ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
      ∀ i ∈ guilty, Slashable (chainClock V) votes i := by
  rcases Nat.le_total c.length d.length with shorter | shorter
  · rcases final_prefix_or_guilty q votes c d fc (final_notarized q votes d fd) shorter with
      continued | guilty
    · exact Or.inl continued
    · exact Or.inr (Or.inr guilty)
  · rcases final_prefix_or_guilty q votes d c fd (final_notarized q votes c fc) shorter with
      continued | guilty
    · exact Or.inr (Or.inl continued)
    · exact Or.inr (Or.inr guilty)

/-- Safety. If the validators outside a set of fewer than `2q - n` abide, any
two final chains are one an extension of the other. -/
theorem safe_when_few_deviate (q : ℕ) (votes : Fin n → Finset (Block V))
    (deviators : Finset (Fin n))
    (follow : ∀ i, i ∉ deviators → Abides (chainClock V) votes i)
    (few : n + deviators.card < 2 * q) (c d : Block V) (fc : Final q votes c)
    (fd : Final q votes d) : c <:+ d ∨ d <:+ c := by
  rcases final_chains_comparable q votes c d fc fd with forward | backward | guilty
  · exact Or.inl forward
  · exact Or.inr backward
  · exact absurd guilty
      (few_deviators_no_guilty (chainClock V) votes q deviators follow few)

end Chains
end Dovetail.Consensus.Accountable
