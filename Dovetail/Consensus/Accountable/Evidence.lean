import Dovetail.Consensus.Accountable.Arena
import Dovetail.Properties.Trace

/-! The library's accountability property, for the vote board.

A run is a sequence of boards, starting empty, in which each board comes from
the one before by a round of votes. A validator follows in a run when in every
round it casts the honest vote. Evidence is a validator and two blocks; it is
available at a board when both blocks are in that validator's record there and
they show equivocation or retreat. The violation is a fork: two final chains
neither of which extends the other.

With a quorum of at least one and of more than half the validators, the runs
are accountable in the library's sense:

* evidence available at any board of a run accuses only validators that did
  not follow in that run;
* a fork at a board of a run comes with evidence at that same board.

The library's property asks only that someone is accused. That at least
`2q - n` validators are is the stronger statement of `Chains`.

Runs here are sequences of boards, not executions of the arena with their
probabilities. That each round of the arena is a round of votes in this sense
is `step_support`; the two are not joined in one statement. -/
namespace Dovetail.Consensus.Accountable

section Evidence
variable {n : ℕ} {V : Type} [DecidableEq V]

/-- The board starts empty and each board comes from the one before by a round
of votes. -/
def IsRun (ρ : Trace (Board n V)) : Prop :=
  ρ 0 = (0, fun _ => ∅) ∧
    ∀ t, ∃ cast : Fin n → Finset (Block V), ρ (t + 1) = advance (ρ t) cast

/-- The sequences of boards that rounds of votes can produce. -/
def boardRuns (n : ℕ) (V : Type) [DecidableEq V] : Set (Trace (Board n V)) :=
  {ρ | IsRun ρ}

/-- In every round the validator casts the honest vote. -/
def Follows (q : ℕ) (ρ : Trace (Board n V)) (i : Fin n) : Prop :=
  ∀ t, ∃ (cast : Fin n → Finset (Block V)) (payload : V),
    ρ (t + 1) = advance (ρ t) cast ∧ cast i = {((ρ t).1 + 1, payload) :: tip q (ρ t).2}

/-- Evidence: a validator and two blocks. -/
abbrev Charge (n : ℕ) (V : Type) := Fin n × Block V × Block V

/-- The two blocks are in the validator's record on the board and show
equivocation or retreat. -/
def OnBoard (s : Board n V) (e : Charge n V) : Prop :=
  e.2.1 ∈ s.2 e.1 ∧ e.2.2 ∈ s.2 e.1 ∧
    ((e.2.1 ≠ e.2.2 ∧ epochOf e.2.1 = epochOf e.2.2) ∨
      (epochOf e.2.1 < epochOf e.2.2 ∧ e.2.2.length < e.2.1.length))

/-- The evidence available at a board. -/
def onBoard (s : Board n V) : Set (Charge n V) := {e | OnBoard s e}

/-- Whom a piece of evidence accuses. -/
def accuses (e : Charge n V) (i : Fin n) : Prop := e.1 = i

/-- Two final chains neither of which extends the other. -/
def Forked (q : ℕ) (s : Board n V) : Prop :=
  ∃ c d : Block V, Final q s.2 c ∧ Final q s.2 d ∧ ¬ c <:+ d ∧ ¬ d <:+ c

/-- Evidence on the board makes its validator slashable. -/
theorem charge_slashable (s : Board n V) (e : Charge n V) (present : OnBoard s e) :
    Slashable (chainClock V) s.2 e.1 := by
  have unfolded : e.2.1 ∈ s.2 e.1 ∧ e.2.2 ∈ s.2 e.1 ∧
      ((e.2.1 ≠ e.2.2 ∧ epochOf e.2.1 = epochOf e.2.2) ∨
        (epochOf e.2.1 < epochOf e.2.2 ∧ e.2.2.length < e.2.1.length)) := present
  obtain ⟨inOne, inTwo, shown⟩ := unfolded
  rcases shown with ⟨differ, same⟩ | ⟨later, shorter⟩
  · exact Or.inl ⟨e.2.1, inOne, e.2.2, inTwo, differ, same⟩
  · exact Or.inr ⟨e.2.1, inOne, e.2.2, inTwo, later, shorter⟩

/-- A validator that follows in a run keeps its record in order at every board. -/
theorem follows_kept (q : ℕ) (pos : 1 ≤ q) (ρ : Trace (Board n V))
    (opened : ρ 0 = (0, fun _ => ∅)) (i : Fin n) (follows : Follows q ρ i) :
    ∀ t, Kept q i (ρ t) := by
  intro t
  induction t with
  | zero =>
    rw [opened]
    exact kept_initial q i
  | succ t ih =>
    obtain ⟨cast, payload, moved, own⟩ := follows t
    rw [moved]
    exact kept_step q pos i (ρ t) cast payload own ih

/-- The run in which nobody ever votes. -/
def quiet (n : ℕ) (V : Type) : Trace (Board n V) := fun t => (t, fun _ => ∅)

/-- The run in which nobody ever votes is one of the sequences of boards that rounds of votes can
produce. -/
theorem quiet_run : quiet n V ∈ boardRuns n V := by
  show quiet n V 0 = (0, fun _ => ∅) ∧
    ∀ t, ∃ cast : Fin n → Finset (Block V), quiet n V (t + 1) = advance (quiet n V t) cast
  refine ⟨rfl, fun t => ⟨fun _ => ∅, ?_⟩⟩
  exact Prod.ext rfl (funext (fun _ => (Finset.union_empty (∅ : Finset (Block V))).symm))

/-- The vote board is accountable in the library's sense. -/
theorem board_accountability (q : ℕ) (pos : 1 ≤ q) (majority : n < 2 * q) :
    Properties.Accountability (fun ρ : Trace (Board n V) => {i : Fin n | ¬ Follows q ρ i})
      (fun s : Board n V => onBoard s) accuses (Forked q) (boardRuns n V) := by
  refine And.intro ⟨quiet n V, quiet_run⟩ (And.intro ?_ ?_)
  · intro ρ run t e present i blamed
    show ¬ Follows q ρ i
    intro follows
    have unfolded : ρ 0 = (0, fun _ => ∅) ∧
        ∀ t, ∃ cast : Fin n → Finset (Block V), ρ (t + 1) = advance (ρ t) cast := run
    have listed : OnBoard (ρ t) e := present
    have guilty := charge_slashable (ρ t) e listed
    have named : e.1 = i := blamed
    rw [named] at guilty
    obtain ⟨_, abides⟩ := follows_kept q pos ρ unfolded.1 i follows t
    exact abides_not_slashable (chainClock V) (ρ t).2 i abides guilty
  · intro ρ _ t forked
    obtain ⟨c, d, fc, fd, forward, backward⟩ := forked
    rcases final_chains_comparable q (ρ t).2 c d fc fd with continued | extended |
      ⟨guilty, many, each⟩
    · exact absurd continued forward
    · exact absurd extended backward
    · have inhabited : 0 < guilty.card := by omega
      obtain ⟨i, member⟩ := Finset.card_pos.mp inhabited
      rcases each i member with ⟨b, hb, b', hb', differ, same⟩ | ⟨b, hb, b', hb', later, shorter⟩
      · have listed : OnBoard (ρ t) ((i, b, b') : Charge n V) := by
          show b ∈ (ρ t).2 i ∧ b' ∈ (ρ t).2 i ∧
            ((b ≠ b' ∧ epochOf b = epochOf b') ∨ (epochOf b < epochOf b' ∧ b'.length < b.length))
          exact ⟨hb, hb', Or.inl ⟨differ, same⟩⟩
        have present : ((i, b, b') : Charge n V) ∈ onBoard (ρ t) := listed
        have named : accuses ((i, b, b') : Charge n V) i := rfl
        exact ⟨t, le_refl t, (i, b, b'), present, i, named⟩
      · have listed : OnBoard (ρ t) ((i, b, b') : Charge n V) := by
          show b ∈ (ρ t).2 i ∧ b' ∈ (ρ t).2 i ∧
            ((b ≠ b' ∧ epochOf b = epochOf b') ∨ (epochOf b < epochOf b' ∧ b'.length < b.length))
          exact ⟨hb, hb', Or.inr ⟨later, shorter⟩⟩
        have present : ((i, b, b') : Charge n V) ∈ onBoard (ρ t) := listed
        have named : accuses ((i, b, b') : Charge n V) i := rfl
        exact ⟨t, le_refl t, (i, b, b'), present, i, named⟩

end Evidence
end Dovetail.Consensus.Accountable
