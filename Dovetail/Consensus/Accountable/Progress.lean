import Dovetail.Consensus.Accountable.Arena

/-! Progress on the public board.

The base says nothing about a block ever becoming final. Here a quorum of
validators follow the honest strategy from the start and hold the same payload,
and the quorum is more than half the validators. The others may do anything.

Then after every round the longest notarized chain on the board is the one the
followers have built, with one block for each epoch, and from the third round
on a new block becomes final in every round.

The reason is that every notarized block has a follower among its voters, a
quorum and the followers together being more than all the validators. So the
notarized blocks are exactly the ones the followers voted for, there is one
longest notarized chain, and all the followers extend it.

This is Streamlet's liveness argument in the setting of the base. The public
board stands for a period in which every vote is seen within its epoch, and
the common payload for the proposal of an honest leader. Leaders in rotation,
epochs in which votes are delayed, and followers that hold different payloads
are not modelled. With fewer followers than a quorum nothing is claimed. -/
noncomputable section
namespace Dovetail.Consensus.Accountable

section Progress
variable {n : ℕ} {V : Type} [DecidableEq V]

/-- The chain with one block for each epoch from one to `t`, all with the same payload. -/
def ladder (p : V) : ℕ → Block V
  | 0 => []
  | t + 1 => (t + 1, p) :: ladder p t

/-- The ladder up to epoch `t` has `t` blocks. -/
theorem ladder_length (p : V) (t : ℕ) : (ladder p t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (ladder p t).length + 1 = t + 1
    rw [ih]

/-- Every chain that the ladder up to epoch `t` extends is the ladder up to some epoch no later
than `t`. -/
theorem ladder_suffix (p : V) (t : ℕ) :
    ∀ s : Block V, s <:+ ladder p t → ∃ k, k ≤ t ∧ s = ladder p k := by
  induction t with
  | zero =>
    intro s suffix
    have empty : s = [] := List.suffix_nil.mp suffix
    exact ⟨0, le_refl 0, empty⟩
  | succ t ih =>
    intro s suffix
    have shaped : s <:+ (t + 1, p) :: ladder p t := suffix
    rcases List.suffix_cons_iff.mp shaped with whole | inner
    · exact ⟨t + 1, le_refl _, whole⟩
    · obtain ⟨k, small, same⟩ := ih s inner
      exact ⟨k, Nat.le_succ_of_le small, same⟩

/-- After `t` rounds the board has counted `t` epochs and each follower has
voted for exactly the first `t` blocks of the ladder. -/
def Climbed (p : V) (t : ℕ) (H : Finset (Fin n)) (s : Board n V) : Prop :=
  s.1 = t ∧ ∀ i ∈ H, ∀ b : Block V, b ∈ s.2 i ↔ ∃ k, 1 ≤ k ∧ k ≤ t ∧ b = ladder p k

/-- On the empty board at epoch zero no epoch has been counted and no follower has voted, which
is the state `Climbed` describes after no rounds. -/
theorem climbed_initial (p : V) (H : Finset (Fin n)) :
    Climbed p 0 H ((0, fun _ => ∅) : Board n V) := by
  refine And.intro rfl ?_
  intro i _ b
  constructor
  · intro member
    exact absurd member (Finset.notMem_empty b)
  · rintro ⟨k, low, high, _⟩
    exfalso
    omega

/-- Every block of the ladder up to the current epoch is notarized. -/
theorem climbed_notarized (q : ℕ) (p : V) (t : ℕ) (H : Finset (Fin n)) (enough : q ≤ H.card)
    (s : Board n V) (climbed : Climbed p t H s) (k : ℕ) (low : 1 ≤ k) (high : k ≤ t) :
    Notarized q s.2 (ladder p k) := by
  obtain ⟨_, record⟩ := climbed
  have inside : H ⊆ voters s.2 (ladder p k) := by
    intro i member
    exact (mem_voters s.2 (ladder p k) i).mpr
      ((record i member (ladder p k)).mpr ⟨k, low, high, rfl⟩)
  have bound := Finset.card_le_card inside
  show q ≤ (voters s.2 (ladder p k)).card
  omega

/-- The ladder up to the current epoch is a notarized chain. -/
theorem climbed_chain (q : ℕ) (p : V) (t : ℕ) (H : Finset (Fin n)) (enough : q ≤ H.card)
    (s : Board n V) (climbed : Climbed p t H s) : ChainNotarized q s.2 (ladder p t) := by
  intro b suffix nonempty
  obtain ⟨k, small, same⟩ := ladder_suffix p t b suffix
  have positive : 1 ≤ k := by
    by_contra absent
    have zero : k = 0 := by omega
    rw [zero] at same
    exact nonempty same
  rw [same]
  exact climbed_notarized q p t H enough s climbed k positive small

/-- Every notarized block is one the followers voted for. -/
theorem notarized_is_rung (q : ℕ) (majority : n < 2 * q) (p : V) (t : ℕ) (H : Finset (Fin n))
    (enough : q ≤ H.card) (s : Board n V) (climbed : Climbed p t H s) (b : Block V)
    (notarized : Notarized q s.2 b) : ∃ k, 1 ≤ k ∧ k ≤ t ∧ b = ladder p k := by
  obtain ⟨_, record⟩ := climbed
  have total := Finset.card_union_add_card_inter (voters s.2 b) H
  have whole : (voters s.2 b ∪ H).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at whole
  have count : q ≤ (voters s.2 b).card := notarized
  have shared : 0 < (voters s.2 b ∩ H).card := by omega
  obtain ⟨i, member⟩ := Finset.card_pos.mp shared
  have parts := Finset.mem_inter.mp member
  exact (record i parts.2 b).mp ((mem_voters s.2 b i).mp parts.1)

/-- The longest notarized chain on the board is the ladder. -/
theorem climbed_tip (q : ℕ) (pos : 1 ≤ q) (majority : n < 2 * q) (p : V) (t : ℕ)
    (H : Finset (Fin n)) (enough : q ≤ H.card) (s : Board n V) (climbed : Climbed p t H s) :
    tip q s.2 = ladder p t := by
  have top := tip_longest q pos s.2 (ladder p t) (climbed_chain q p t H enough s climbed)
  rw [ladder_length] at top
  by_cases empty : tip q s.2 = []
  · rw [empty] at top
    have len : ([] : Block V).length = 0 := rfl
    have zero : t = 0 := by omega
    have base : tip q s.2 = ladder p 0 := empty
    rw [zero]
    exact base
  · have block : Notarized q s.2 (tip q s.2) :=
      tip_notarized q s.2 (tip q s.2) (List.suffix_refl _) empty
    obtain ⟨k, _, small, same⟩ :=
      notarized_is_rung q majority p t H enough s climbed (tip q s.2) block
    have size : (tip q s.2).length = k := (congrArg List.length same).trans (ladder_length p k)
    have level : k = t := by omega
    exact same.trans (congrArg (ladder p) level)

/-- A round in which every follower casts the honest vote adds one block to the ladder. -/
theorem climbed_step (q : ℕ) (pos : 1 ≤ q) (majority : n < 2 * q) (p : V) (t : ℕ)
    (H : Finset (Fin n)) (enough : q ≤ H.card) (s : Board n V)
    (cast : Fin n → Finset (Block V)) (climbed : Climbed p t H s)
    (own : ∀ i ∈ H, cast i = {(s.1 + 1, p) :: tip q s.2}) :
    Climbed p (t + 1) H (advance s cast) := by
  have top := climbed_tip q pos majority p t H enough s climbed
  obtain ⟨clock, record⟩ := climbed
  have fresh : (s.1 + 1, p) :: tip q s.2 = ladder p (t + 1) := by
    rw [clock, top] <;> rfl
  refine And.intro ?_ ?_
  · show s.1 + 1 = t + 1
    rw [clock]
  · intro i member b
    show b ∈ s.2 i ∪ cast i ↔ ∃ k, 1 ≤ k ∧ k ≤ t + 1 ∧ b = ladder p k
    rw [own i member, Finset.mem_union, Finset.mem_singleton, fresh, record i member b]
    constructor
    · rintro (⟨k, low, high, same⟩ | same)
      · exact ⟨k, low, Nat.le_succ_of_le high, same⟩
      · exact ⟨t + 1, by omega, le_refl _, same⟩
    · rintro ⟨k, low, high, same⟩
      by_cases last : k = t + 1
      · exact Or.inr (same.trans (congrArg (ladder p) last))
      · exact Or.inl ⟨k, low, by omega, same⟩

/-- Followers that hold the same payload climb the ladder, at every board any
profile of the others can reach. -/
theorem followers_climb (q : ℕ) (pos : 1 ≤ q) (majority : n < 2 * q) (H : Finset (Fin n))
    (enough : q ≤ H.card) (p : V) (θ : (arena n V).Types) (σ : (arena n V).Profile)
    (follow : ∀ i ∈ H, σ i = honest q n V i) (common : ∀ i ∈ H, θ i = p) :
    ∀ (t : ℕ) (h : (arena n V).Hist),
      h ∈ ((arena n V).run θ σ (environment n V) t).support →
        Climbed p t H (History.current h) := by
  intro t
  induction t with
  | zero =>
    intro h reached
    have began : h ∈ ((PMF.pure ((0, fun _ => ∅) : Board n V)).map History.start).support :=
      reached
    obtain ⟨s, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
    have start : s = (0, fun _ => ∅) := (PMF.mem_support_pure_iff _ _).mp opened
    subst start
    exact climbed_initial p H
  | succ t ih =>
    intro h reached
    have outer : h ∈ (((arena n V).run θ σ (environment n V) t).bind
        ((arena n V).next θ σ (environment n V))).support := reached
    obtain ⟨h0, reached0, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
    obtain ⟨cast, support, final⟩ := step_support θ σ h0 h later
    have own : ∀ i ∈ H, cast i =
        {((History.current h0).1 + 1, p) :: tip q (History.current h0).2} := by
      intro i member
      have possible := support i
      rw [follow i member] at possible
      have mine : cast i =
          {((History.current h0).1 + 1, θ i) :: tip q (History.current h0).2} :=
        (PMF.mem_support_pure_iff _ _).mp possible
      rw [common i member] at mine
      exact mine
    rw [final]
    exact climbed_step q pos majority p t H enough (History.current h0) cast
      (ih h0 reached0) own

/-- Once the ladder has three more blocks, the chain below its newest block is final. -/
theorem ladder_final (q : ℕ) (p : V) (k : ℕ) (H : Finset (Fin n)) (enough : q ≤ H.card)
    (s : Board n V) (climbed : Climbed p (k + 3) H s) : Final q s.2 (ladder p (k + 2)) := by
  have whole : ChainNotarized q s.2 ((k + 3, p) :: ladder p (k + 2)) :=
    climbed_chain q p (k + 3) H enough s climbed
  show ∃ (top mid low : ℕ × V) (rest : Block V), ladder p (k + 2) = mid :: low :: rest ∧
    top.1 = mid.1 + 1 ∧ mid.1 = low.1 + 1 ∧ ChainNotarized q s.2 (top :: ladder p (k + 2))
  exact ⟨(k + 3, p), (k + 2, p), (k + 1, p), ladder p k, rfl, rfl, rfl, whole⟩

/-- Progress. If a quorum of more than half the validators follow the honest
strategy and hold the same payload, then whatever the others do, from the third
round on a new block is final after every round. -/
theorem followers_finalize (q : ℕ) (pos : 1 ≤ q) (majority : n < 2 * q) (H : Finset (Fin n))
    (enough : q ≤ H.card) (p : V) (θ : (arena n V).Types) (σ : (arena n V).Profile)
    (follow : ∀ i ∈ H, σ i = honest q n V i) (common : ∀ i ∈ H, θ i = p) (k : ℕ)
    (h : (arena n V).Hist)
    (reached : h ∈ ((arena n V).run θ σ (environment n V) (k + 3)).support) :
    Final q (History.current h).2 (ladder p (k + 2)) :=
  ladder_final q p k H enough (History.current h)
    (followers_climb q pos majority H enough p θ σ follow common (k + 3) h reached)

end Progress
end Dovetail.Consensus.Accountable
