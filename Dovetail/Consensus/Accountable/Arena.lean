import Dovetail.Consensus.Accountable.Chains
import Dovetail.OperationalContext
import Dovetail.IndependentLaws
import Mathlib.Data.Nat.Find

/-! An arena for chained voting on a public board.

There are `n` validators and a board that records every vote and counts the
epochs. Each round is an epoch. In a round every validator reads the board and
submits a set of votes, for any blocks at all; the board adds them to that
validator's record and moves to the next epoch. Votes are attributed to whoever
cast them: signatures are ideal. A validator's private type is the payload it
proposes.

The honest strategy casts one vote in each epoch: for the block that puts its
own payload, at that epoch, on top of a longest notarized chain on the board.
There are no leaders and no utilities; nothing here is a claim about progress
or about incentives.

* No false accusation. A validator that follows the honest strategy is never
  slashable: at every board any profile of the others can reach, after any
  number of rounds, its votes are one for each epoch and never for a shorter
  block than before.
* Safety. If the validators outside a set of fewer than `2q - n` follow the
  honest strategy, then at every reachable board any two final chains are one
  an extension of the other.

The quorum must be at least one, so that a notarized block has a voter and the
notarized chains on a board have a longest. -/
noncomputable section
namespace Dovetail.Consensus.Accountable

/-- The board: the number of epochs completed, and each validator's votes. -/
abbrev Board (n : ℕ) (V : Type) := ℕ × (Fin n → Finset (Block V))

section Play
variable {n : ℕ} {V : Type} [DecidableEq V]

/-- One round: the votes cast are added and the epoch moves on. -/
def advance (s : Board n V) (cast : Fin n → Finset (Block V)) : Board n V :=
  (s.1 + 1, fun j => s.2 j ∪ cast j)

/-- Some notarized chain has this length. -/
def LengthAttained (q : ℕ) (votes : Fin n → Finset (Block V)) (k : ℕ) : Prop :=
  ∃ c : Block V, ChainNotarized q votes c ∧ c.length = k

/-- The length of the longest block anyone has voted for. -/
def reach (votes : Fin n → Finset (Block V)) : ℕ :=
  (Finset.univ.biUnion votes).sup List.length

/-- With a quorum of at least one, a notarized block has a voter. -/
theorem notarized_seen (q : ℕ) (pos : 1 ≤ q) (votes : Fin n → Finset (Block V)) (b : Block V)
    (notarized : Notarized q votes b) : ∃ i, b ∈ votes i := by
  have count : q ≤ (voters votes b).card := notarized
  have positive : 0 < (voters votes b).card := by omega
  obtain ⟨i, member⟩ := Finset.card_pos.mp positive
  exact ⟨i, (mem_voters votes b i).mp member⟩

/-- With a quorum of at least one, a notarized chain is no longer than the longest block anyone
has voted for. -/
theorem length_le_reach (q : ℕ) (pos : 1 ≤ q) (votes : Fin n → Finset (Block V))
    (d : Block V) (notarized : ChainNotarized q votes d) : d.length ≤ reach votes := by
  cases d with
  | nil => exact Nat.zero_le _
  | cons entry rest =>
    obtain ⟨i, member⟩ := notarized_seen q pos votes (entry :: rest)
      (notarized (entry :: rest) (List.suffix_refl _) (List.cons_ne_nil _ _))
    exact Finset.le_sup (f := List.length)
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, member⟩)

/-- With a quorum of at least one, the notarized chains on a board have a longest. -/
theorem longest_exists (q : ℕ) (pos : 1 ≤ q) (votes : Fin n → Finset (Block V)) :
    ∃ c : Block V, ChainNotarized q votes c ∧
      ∀ d : Block V, ChainNotarized q votes d → d.length ≤ c.length := by
  classical
  have base : LengthAttained q votes 0 := ⟨[], chainNotarized_nil q votes, rfl⟩
  have top : LengthAttained q votes (Nat.findGreatest (LengthAttained q votes) (reach votes)) :=
    Nat.findGreatest_spec (Nat.zero_le _) base
  obtain ⟨c, notarized, size⟩ := top
  refine ⟨c, notarized, fun d other => ?_⟩
  have found : d.length ≤ Nat.findGreatest (LengthAttained q votes) (reach votes) :=
    Nat.le_findGreatest (length_le_reach q pos votes d other) ⟨d, other, rfl⟩
  omega

open Classical in
/-- A longest notarized chain on the board, and genesis if there is none. -/
def tip (q : ℕ) (votes : Fin n → Finset (Block V)) : Block V :=
  if h : ∃ c : Block V, ChainNotarized q votes c ∧
      ∀ d : Block V, ChainNotarized q votes d → d.length ≤ c.length
    then h.choose else []

/-- For every quorum and record of votes, the chain the honest strategy builds on is a notarized
chain. -/
theorem tip_notarized (q : ℕ) (votes : Fin n → Finset (Block V)) :
    ChainNotarized q votes (tip q votes) := by
  unfold tip
  split
  · rename_i h
    exact h.choose_spec.1
  · exact chainNotarized_nil q votes

/-- With a quorum of at least one, no notarized chain on the board is longer than the chain the
honest strategy builds on. -/
theorem tip_longest (q : ℕ) (pos : 1 ≤ q) (votes : Fin n → Finset (Block V)) (d : Block V)
    (notarized : ChainNotarized q votes d) : d.length ≤ (tip q votes).length := by
  unfold tip
  split
  · rename_i h
    exact h.choose_spec.2 d notarized
  · rename_i missing
    exact absurd (longest_exists q pos votes) missing

abbrev arena (n : ℕ) (V : Type) [DecidableEq V] : Arena n where
  State := Board n V
  Event := Unit
  Action := fun _ => Finset (Block V)
  EnvAction := Unit
  PrivateType := fun _ => V
  View := fun _ => Board n V
  EnvView := Unit
  initial _ := PMF.pure (0, fun _ => ∅)
  step s _ cast := PMF.pure (advance s cast, [])
  observe _ h := History.current h
  envObserve _ := ()

def environment (n : ℕ) (V : Type) [DecidableEq V] : (arena n V).Environment :=
  fun _ => PMF.pure ()

/-- The honest strategy: one vote, for one's own payload at this epoch on top of
a longest notarized chain on the board. -/
def honest (q n : ℕ) (V : Type) [DecidableEq V] : (arena n V).Profile :=
  fun _ payload (s : Board n V) =>
    PMF.pure ({(s.1 + 1, payload) :: tip q s.2} : Finset (Block V))

def context (n : ℕ) (V : Type) [DecidableEq V] (payload : V) :
    OperationalContext (arena n V) where
  prior := PMF.pure (fun _ => payload)
  environments := {environment n V}
  environments_nonempty := ⟨environment n V, rfl⟩
  horizon := 6
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using
      (summable_zero : Summable (fun _ : (arena n V).Hist => (0 : ℝ)))

/-- One round under any profile: the new board comes from the old one by a
round of votes, each of which its validator's strategy can cast. -/
theorem step_support (θ : (arena n V).Types) (σ : (arena n V).Profile)
    (h h' : (arena n V).Hist)
    (reached : h' ∈ ((arena n V).next θ σ (environment n V) h).support) :
    ∃ cast : Fin n → Finset (Block V),
      (∀ j, cast j ∈ (σ j (θ j) (History.current h)).support) ∧
        History.current h' = advance (History.current h) cast := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨a, ha, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  have settled : out ∈ (PMF.pure
      ((advance (History.current h) a, ([] : List Unit)))).support := ho
  have landed : out = (advance (History.current h) a, []) :=
    (PMF.mem_support_pure_iff _ _).mp settled
  refine ⟨a, ?_, ?_⟩
  · intro j
    exact independent_support _ a ha j
  · rw [landed] <;> rfl

/-- What holds of a follower's record at every board: each of its votes is for a
block of an epoch already begun whose parent is a notarized chain, and its
votes abide. -/
def Kept (q : ℕ) (i : Fin n) (s : Board n V) : Prop :=
  (∀ b ∈ s.2 i, ∃ (entry : ℕ × V) (parent : Block V),
      b = entry :: parent ∧ entry.1 ≤ s.1 ∧ ChainNotarized q s.2 parent) ∧
    Abides (chainClock V) s.2 i

/-- On the empty board at epoch zero, what holds of a follower's record holds for every
validator. -/
theorem kept_initial (q : ℕ) (i : Fin n) : Kept q i ((0, fun _ => ∅) : Board n V) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro b member
    exact absurd member (Finset.notMem_empty b)
  · intro b member
    exact absurd member (Finset.notMem_empty b)
  · intro b member
    exact absurd member (Finset.notMem_empty b)

/-- A round in which the validator casts the honest vote keeps its record in order. -/
theorem kept_step (q : ℕ) (pos : 1 ≤ q) (i : Fin n) (s : Board n V)
    (cast : Fin n → Finset (Block V)) (payload : V)
    (own : cast i = {(s.1 + 1, payload) :: tip q s.2}) (kept : Kept q i s) :
    Kept q i (advance s cast) := by
  obtain ⟨shape, single, steady⟩ := kept
  have more : ∀ j, s.2 j ⊆ (advance s cast).2 j := by
    intro j b member
    show b ∈ s.2 j ∪ cast j
    exact Finset.mem_union.mpr (Or.inl member)
  have mine : ∀ b : Block V, b ∈ (advance s cast).2 i ↔
      b ∈ s.2 i ∨ b = (s.1 + 1, payload) :: tip q s.2 := by
    intro b
    show b ∈ s.2 i ∪ cast i ↔ b ∈ s.2 i ∨ b = (s.1 + 1, payload) :: tip q s.2
    rw [own, Finset.mem_union, Finset.mem_singleton]
  have oldEpoch : ∀ b ∈ s.2 i, epochOf b ≤ s.1 := by
    intro b member
    obtain ⟨entry, parent, form, early, _⟩ := shape b member
    rw [form]
    exact early
  have oldLength : ∀ b ∈ s.2 i, b.length ≤ (tip q s.2).length + 1 := by
    intro b member
    obtain ⟨entry, parent, form, _, notarized⟩ := shape b member
    have bound := tip_longest q pos s.2 parent notarized
    rw [form]
    show parent.length + 1 ≤ (tip q s.2).length + 1
    omega
  have newEpoch : epochOf ((s.1 + 1, payload) :: tip q s.2) = s.1 + 1 := rfl
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro b member
    rcases (mine b).mp member with old | fresh
    · obtain ⟨entry, parent, form, early, notarized⟩ := shape b old
      exact ⟨entry, parent, form, Nat.le_succ_of_le early,
        chainNotarized_mono q s.2 (advance s cast).2 more parent notarized⟩
    · exact ⟨(s.1 + 1, payload), tip q s.2, fresh, le_refl _,
        chainNotarized_mono q s.2 (advance s cast).2 more (tip q s.2) (tip_notarized q s.2)⟩
  · intro b hb b' hb' same
    rcases (mine b).mp hb with old | fresh
    · rcases (mine b').mp hb' with old' | fresh'
      · exact single b old b' old' same
      · exfalso
        have early := oldEpoch b old
        rw [fresh'] at same
        have late : epochOf b = s.1 + 1 := same.trans newEpoch
        omega
    · rcases (mine b').mp hb' with old' | fresh'
      · exfalso
        have early := oldEpoch b' old'
        rw [fresh] at same
        have late : s.1 + 1 = epochOf b' := newEpoch.symm.trans same
        omega
      · rw [fresh, fresh']
  · intro b hb b' hb' later
    rcases (mine b).mp hb with old | fresh
    · rcases (mine b').mp hb' with old' | fresh'
      · exact steady b old b' old' later
      · rw [fresh']
        exact oldLength b old
    · rcases (mine b').mp hb' with old' | fresh'
      · exfalso
        have early := oldEpoch b' old'
        rw [fresh] at later
        have after : s.1 + 1 < epochOf b' := later
        omega
      · exfalso
        rw [fresh, fresh'] at later
        exact Nat.lt_irrefl _ later

/-- A follower's record is in order at every board any profile can reach. -/
theorem follower_kept (q : ℕ) (pos : 1 ≤ q) (θ : (arena n V).Types) (σ : (arena n V).Profile)
    (i : Fin n) (follow : σ i = honest q n V i) :
    ∀ (t : ℕ) (h : (arena n V).Hist),
      h ∈ ((arena n V).run θ σ (environment n V) t).support → Kept q i (History.current h) := by
  intro t
  induction t with
  | zero =>
    intro h reached
    have began : h ∈ ((PMF.pure ((0, fun _ => ∅) : Board n V)).map History.start).support :=
      reached
    obtain ⟨s, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
    have start : s = (0, fun _ => ∅) := (PMF.mem_support_pure_iff _ _).mp opened
    subst start
    exact kept_initial q i
  | succ t ih =>
    intro h reached
    have outer : h ∈ (((arena n V).run θ σ (environment n V) t).bind
        ((arena n V).next θ σ (environment n V))).support := reached
    obtain ⟨h0, reached0, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
    obtain ⟨cast, support, final⟩ := step_support θ σ h0 h later
    have possible := support i
    rw [follow] at possible
    have own : cast i =
        {((History.current h0).1 + 1, θ i) :: tip q (History.current h0).2} :=
      (PMF.mem_support_pure_iff _ _).mp possible
    rw [final]
    exact kept_step q pos i (History.current h0) cast (θ i) own (ih h0 reached0)

/-- No false accusation. A validator that follows the honest strategy is never
slashable, whatever the others do and however long the execution. -/
theorem follower_never_slashable (q : ℕ) (pos : 1 ≤ q) (θ : (arena n V).Types)
    (σ : (arena n V).Profile) (i : Fin n) (follow : σ i = honest q n V i) (t : ℕ)
    (h : (arena n V).Hist)
    (reached : h ∈ ((arena n V).run θ σ (environment n V) t).support) :
    ¬ Slashable (chainClock V) (History.current h).2 i := by
  obtain ⟨_, abides⟩ := follower_kept q pos θ σ i follow t h reached
  exact abides_not_slashable (chainClock V) (History.current h).2 i abides

/-- Safety in the arena. If the validators outside a set of fewer than `2q - n`
follow the honest strategy, then at every reachable board any two final chains
are one an extension of the other. -/
theorem arena_safe (q : ℕ) (pos : 1 ≤ q) (θ : (arena n V).Types) (σ : (arena n V).Profile)
    (deviators : Finset (Fin n)) (follow : ∀ i, i ∉ deviators → σ i = honest q n V i)
    (few : n + deviators.card < 2 * q) (t : ℕ) (h : (arena n V).Hist)
    (reached : h ∈ ((arena n V).run θ σ (environment n V) t).support) (c d : Block V)
    (fc : Final q (History.current h).2 c) (fd : Final q (History.current h).2 d) :
    c <:+ d ∨ d <:+ c := by
  have abide : ∀ i, i ∉ deviators → Abides (chainClock V) (History.current h).2 i := by
    intro i outside
    obtain ⟨_, abides⟩ := follower_kept q pos θ σ i (follow i outside) t h reached
    exact abides
  exact safe_when_few_deviate q (History.current h).2 deviators abide few c d fc fd

end Play
end Dovetail.Consensus.Accountable
