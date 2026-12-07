import Dovetail.Consensus.Accountable.Chains

/-! Validators that see different things.

On the public board every validator reads every vote. Here a validator has
seen only some of the votes when it casts one of its own, and what it has seen
only grows.

* No false accusation still holds. Suppose each of a validator's votes is for a
  block on top of a longest notarized chain among the votes it had seen then,
  what it has seen grows from one epoch to the next, and it casts one vote for
  each epoch. Then its votes abide, so it is not slashable. Nothing is assumed
  about how what it has seen relates to what others have seen.
* Evidence does not depend on the view. A validator that is slashable on part
  of the votes is slashable on all of them, so an observer that sees only part
  never convicts wrongly.
* Whoever holds two conflicting certificates holds the evidence. If the votes
  an observer has seen make two chains final and neither extends the other, at
  least `2q - n` validators are slashable on those votes alone.

So accountable safety is unchanged, and what partial views add is a condition
on delivery: someone must see both sets of votes. Message delays, and the
table of the base's tightness example as an execution with two views, are not
modelled. -/
namespace Dovetail.Consensus.Accountable

section Mono
variable {n : ℕ} {B : Type} [DecidableEq B]

/-- A validator that is slashable on part of the votes is slashable on all of them. -/
theorem slashable_mono (K : Clock B) (seen votes : Fin n → Finset B)
    (part : ∀ j, seen j ⊆ votes j) (i : Fin n) (slashable : Slashable K seen i) :
    Slashable K votes i := by
  rcases slashable with ⟨b, hb, b', hb', differ, same⟩ | ⟨b, hb, b', hb', later, shorter⟩
  · exact Or.inl ⟨b, part i hb, b', part i hb', differ, same⟩
  · exact Or.inr ⟨b, part i hb, b', part i hb', later, shorter⟩

end Mono

section Views
variable {n : ℕ} {V : Type} [DecidableEq V]

/-- The rule for a validator that sees only part of the votes. `view b` is what
it had seen when it cast its vote for `b`. -/
def LocalRule (q : ℕ) (votes : Fin n → Finset (Block V)) (i : Fin n)
    (view : Block V → Fin n → Finset (Block V)) : Prop :=
  (∀ b ∈ votes i, ∃ (entry : ℕ × V) (parent : Block V), b = entry :: parent ∧
      ChainNotarized q (view b) parent ∧
      ∀ d : Block V, ChainNotarized q (view b) d → d.length ≤ parent.length) ∧
    (∀ b ∈ votes i, ∀ b' ∈ votes i, epochOf b < epochOf b' → ∀ j, view b j ⊆ view b' j) ∧
    (∀ b ∈ votes i, ∀ b' ∈ votes i, epochOf b = epochOf b' → b = b')

/-- No false accusation with partial views: a validator that keeps the rule on
what it has seen abides. -/
theorem local_rule_abides (q : ℕ) (votes : Fin n → Finset (Block V)) (i : Fin n)
    (view : Block V → Fin n → Finset (Block V)) (rule : LocalRule q votes i view) :
    Abides (chainClock V) votes i := by
  obtain ⟨built, grows, single⟩ := rule
  refine ⟨single, fun b hb b' hb' later => ?_⟩
  obtain ⟨entry, parent, form, notarized, _⟩ := built b hb
  obtain ⟨entry', parent', form', _, longest⟩ := built b' hb'
  have carried : ChainNotarized q (view b') parent :=
    chainNotarized_mono q (view b) (view b') (grows b hb b' hb' later) parent notarized
  have bound := longest parent carried
  rw [form, form']
  show parent.length + 1 ≤ parent'.length + 1
  omega

/-- A validator that keeps the rule on what it has seen is not slashable. -/
theorem local_rule_not_slashable (q : ℕ) (votes : Fin n → Finset (Block V)) (i : Fin n)
    (view : Block V → Fin n → Finset (Block V)) (rule : LocalRule q votes i view) :
    ¬ Slashable (chainClock V) votes i :=
  abides_not_slashable (chainClock V) votes i (local_rule_abides q votes i view rule)

/-- Whoever holds two conflicting certificates holds the evidence. -/
theorem certificates_carry_evidence (q : ℕ) (seen votes : Fin n → Finset (Block V))
    (part : ∀ j, seen j ⊆ votes j) (c d : Block V) (fc : Final q seen c)
    (fd : Final q seen d) :
    c <:+ d ∨ d <:+ c ∨ ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
      ∀ i ∈ guilty, Slashable (chainClock V) seen i ∧ Slashable (chainClock V) votes i := by
  rcases final_chains_comparable q seen c d fc fd with continued | extended |
    ⟨guilty, many, each⟩
  · exact Or.inl continued
  · exact Or.inr (Or.inl extended)
  · exact Or.inr (Or.inr ⟨guilty, many, fun i member =>
      ⟨each i member, slashable_mono (chainClock V) seen votes part i (each i member)⟩⟩)

end Views
end Dovetail.Consensus.Accountable
