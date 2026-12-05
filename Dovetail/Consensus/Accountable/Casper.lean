import Dovetail.Consensus.Accountable.Slashing

/-! Casper's two conditions, in the same frame.

In Casper's finality gadget a vote is a link from a source checkpoint to a
target checkpoint, and a checkpoint has a height. A link with votes from at
least `q` validators is a supermajority link. A checkpoint is justified when a
chain of supermajority links with rising heights leads to it from the root, and
finalized when it is justified and a supermajority link leads from it to a
checkpoint one higher.

A validator is slashable when two of its own votes show one of two things:

* *double vote*: two different links whose targets have the same height;
* *surround vote*: one link whose source is lower and whose target is higher
  than those of another.

The result is the core of Casper's accountable safety. Let a checkpoint be
finalized. Then every justified checkpoint is lower than it, or is justified
through it, or at least `2q - n` validators are slashable.

In Casper the checkpoints form a tree and a link leads from a checkpoint to one
of its descendants, so a checkpoint justified through the finalized one is one
of its descendants. Two finalized checkpoints neither of which descends from
the other then convict `2q - n` validators. The tree is not modelled here; the
statement is about chains of links.

Compared with the two conditions of `Slashing`: a double vote is equivocation
with heights for epochs; a surround vote and a retreat are different
conditions, each fitted to its own rule for finality. That a validator
following Casper's rules is never slashable, Casper's liveness, and changing
validator sets are not covered. The proof follows the argument of the paper as
reconstructed here. -/
namespace Dovetail.Consensus.Accountable

section Casper
variable {n : ℕ} {C : Type} [DecidableEq C]

/-- Two different votes whose targets have the same height. -/
def DoubleVotes (height : C → ℕ) (votes : Fin n → Finset (C × C)) (i : Fin n) : Prop :=
  ∃ l ∈ votes i, ∃ l' ∈ votes i, l ≠ l' ∧ height l.2 = height l'.2

/-- A vote whose source is lower and whose target is higher than another's. -/
def Surrounds (height : C → ℕ) (votes : Fin n → Finset (C × C)) (i : Fin n) : Prop :=
  ∃ l ∈ votes i, ∃ l' ∈ votes i,
    height l.1 < height l'.1 ∧ height l'.1 < height l'.2 ∧ height l'.2 < height l.2

/-- Two of the validator's own votes convict it under Casper's conditions. -/
def CasperSlashable (height : C → ℕ) (votes : Fin n → Finset (C × C)) (i : Fin n) : Prop :=
  DoubleVotes height votes i ∨ Surrounds height votes i

/-- If everyone who voted for both of two supermajority links is slashable, at
least `2q - n` validators are slashable. -/
theorem casper_pair (height : C → ℕ) (votes : Fin n → Finset (C × C)) (q : ℕ) (l l' : C × C)
    (hl : Notarized q votes l) (hl' : Notarized q votes l')
    (each : ∀ i, l ∈ votes i → l' ∈ votes i → CasperSlashable height votes i) :
    ∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
      ∀ i ∈ guilty, CasperSlashable height votes i :=
  ⟨voters votes l ∩ voters votes l', common_voters votes q l l' hl hl', fun i member =>
    each i ((mem_voters votes l i).mp (Finset.mem_inter.mp member).1)
      ((mem_voters votes l' i).mp (Finset.mem_inter.mp member).2)⟩

/-- A chain of supermajority links with rising heights leads from `a` to the checkpoint. -/
inductive Reaches (height : C → ℕ) (q : ℕ) (votes : Fin n → Finset (C × C)) (a : C) :
    C → Prop
  | start : Reaches height q votes a a
  | link (x y : C) : Reaches height q votes a x → Notarized q votes (x, y) →
      height x < height y → Reaches height q votes a y

/-- If a chain of supermajority links with rising heights leads from one checkpoint to another, the
first is no higher than the second. -/
theorem reaches_height (height : C → ℕ) (q : ℕ) (votes : Fin n → Finset (C × C)) (a b : C)
    (chain : Reaches height q votes a b) : height a ≤ height b := by
  induction chain with
  | start => exact le_refl _
  | link _ _ _ _ rising ih => omega

/-- A checkpoint reached from `a` that is no higher than `a` is `a`. -/
theorem reaches_level (height : C → ℕ) (q : ℕ) (votes : Fin n → Finset (C × C)) (a b : C)
    (chain : Reaches height q votes a b) (level : height b ≤ height a) : b = a := by
  cases chain with
  | start => rfl
  | link x _ before _ rising =>
    have low := reaches_height height q votes a x before
    exfalso
    omega

/-- A checkpoint reached from `a` other than `a` has a supermajority link into it. -/
theorem reaches_incoming (height : C → ℕ) (q : ℕ) (votes : Fin n → Finset (C × C)) (a b : C)
    (chain : Reaches height q votes a b) (other : b ≠ a) :
    ∃ w : C, Notarized q votes (w, b) := by
  cases chain with
  | start => exact absurd rfl other
  | link x _ _ notarized _ => exact ⟨x, notarized⟩

/-- Casper's accountable safety, for chains of links. If `a` is justified from
the root and a supermajority link leads from it to a checkpoint one higher,
then every checkpoint justified from the root is lower than `a`, or is
justified through `a`, or at least `2q - n` validators are slashable. -/
theorem casper_accountable (height : C → ℕ) (q : ℕ) (votes : Fin n → Finset (C × C))
    (r a a' : C) (justified : Reaches height q votes r a)
    (finalizing : Notarized q votes (a, a')) (child : height a' = height a + 1) (b : C)
    (other : Reaches height q votes r b) :
    (∃ guilty : Finset (Fin n), 2 * q ≤ n + guilty.card ∧
        ∀ i ∈ guilty, CasperSlashable height votes i) ∨
      height b < height a ∨ Reaches height q votes a b := by
  induction other with
  | start =>
    rcases Nat.lt_or_ge (height r) (height a) with below | level
    · exact Or.inr (Or.inl below)
    · have same : a = r := reaches_level height q votes r a justified level
      have here : Reaches height q votes a r := by
        rw [same]
        exact Reaches.start
      exact Or.inr (Or.inr here)
  | link x y before notarized rising ih =>
    rcases ih with guilty | below | through
    · exact Or.inl guilty
    · rcases Nat.lt_trichotomy (height y) (height a) with under | level | over
      · exact Or.inr (Or.inl under)
      · by_cases same : y = a
        · have here : Reaches height q votes a y := by
            rw [same]
            exact Reaches.start
          exact Or.inr (Or.inr here)
        · have rootLow := reaches_height height q votes r x before
          have differs : a ≠ r := by
            intro equal
            rw [equal] at below
            omega
          obtain ⟨w, incoming⟩ := reaches_incoming height q votes r a justified differs
          have apart : (x, y) ≠ (w, a) := fun equal => same (congrArg Prod.snd equal)
          exact Or.inl (casper_pair height votes q (x, y) (w, a) notarized incoming
            (fun _ inOne inTwo => Or.inl ⟨(x, y), inOne, (w, a), inTwo, apart, level⟩))
      · have apart : (x, y) ≠ (a, a') := by
          intro equal
          have sameSource : x = a := congrArg Prod.fst equal
          rw [sameSource] at below
          exact Nat.lt_irrefl _ below
        rcases Nat.lt_or_ge (height a') (height y) with far | near
        · have inner : height a < height a' := by omega
          exact Or.inl (casper_pair height votes q (x, y) (a, a') notarized finalizing
            (fun _ inOne inTwo => Or.inr ⟨(x, y), inOne, (a, a'), inTwo, below, inner, far⟩))
        · have sameTarget : height y = height a' := by omega
          exact Or.inl (casper_pair height votes q (x, y) (a, a') notarized finalizing
            (fun _ inOne inTwo => Or.inl ⟨(x, y), inOne, (a, a'), inTwo, apart, sameTarget⟩))
    · exact Or.inr (Or.inr (Reaches.link x y through notarized rising))

end Casper
end Dovetail.Consensus.Accountable
