import Dovetail.Consensus.Accountable.Arena

/-! Stakes: what a fork costs.

Each validator has posted a stake, and the stake of a validator that the votes
convict is destroyed. Nothing else is assumed about who misbehaves.

* A validator that abides is never among the convicted, so it keeps its stake.
  In the arena that holds for every validator that follows the honest strategy,
  whatever the others do.
* If every stake is at least some amount, a fork destroys at least `2q - n`
  times that amount.
* Leave aside any set of validators that do not care about their stakes. The
  convicted validators outside the set lose at least `2q - n` less the size of
  the set, times that amount. With `t` Byzantine validators this is what a fork
  costs the others between them.
* So if what those others gain from the fork is below that, the fork does not
  pay for them.

The count with a set left aside is worked out here and is not taken from the
literature. What is gained from a fork is a parameter. That the evidence
reaches whoever destroys the stake, and that the stake is still there, are
assumed. Nothing here is a game: no strategies are compared beyond this one
inequality. -/
noncomputable section
namespace Dovetail.Consensus.Accountable
open scoped BigOperators

section Stakes
variable {n : ℕ} {B : Type} [DecidableEq B]

open Classical in
/-- The validators that the votes convict. -/
def slashed (K : Clock B) (votes : Fin n → Finset B) : Finset (Fin n) :=
  Finset.univ.filter (fun i => Slashable K votes i)

/-- A validator is among those the votes convict exactly when it is slashable. -/
theorem mem_slashed (K : Clock B) (votes : Fin n → Finset B) (i : Fin n) :
    i ∈ slashed K votes ↔ Slashable K votes i := by
  classical
  unfold slashed
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

/-- The stake destroyed. -/
def burned (K : Clock B) (votes : Fin n → Finset B) (stake : Fin n → ℝ) : ℝ :=
  ∑ i ∈ slashed K votes, stake i

/-- A validator that abides keeps its stake. -/
theorem abider_not_slashed (K : Clock B) (votes : Fin n → Finset B) (i : Fin n)
    (abides : Abides K votes i) : i ∉ slashed K votes :=
  fun member => abides_not_slashable K votes i abides ((mem_slashed K votes i).mp member)

/-- If at least `2q - n` validators are convicted and every stake is at least
`least`, the convicted validators outside any set lose at least `2q - n` less
the size of that set, times `least`. -/
theorem convicted_loss (K : Clock B) (votes : Fin n → Finset B) (stake : Fin n → ℝ)
    (least : ℝ) (each : ∀ i, least ≤ stake i) (nonneg : 0 ≤ least) (q : ℕ)
    (exempt guilty : Finset (Fin n)) (many : 2 * q ≤ n + guilty.card)
    (convicted : ∀ i ∈ guilty, Slashable K votes i) :
    least * (2 * (q : ℝ) - (n : ℝ) - (exempt.card : ℝ)) ≤
      ∑ i ∈ slashed K votes \ exempt, stake i := by
  have inside : guilty \ exempt ⊆ slashed K votes \ exempt := by
    intro i member
    have parts := Finset.mem_sdiff.mp member
    exact Finset.mem_sdiff.mpr ⟨(mem_slashed K votes i).mpr (convicted i parts.1), parts.2⟩
  have partSum : ∑ i ∈ guilty \ exempt, stake i ≤ ∑ i ∈ slashed K votes \ exempt, stake i :=
    Finset.sum_le_sum_of_subset_of_nonneg inside (fun i _ _ => nonneg.trans (each i))
  have counted : ((guilty \ exempt).card : ℝ) * least ≤ ∑ i ∈ guilty \ exempt, stake i := by
    have raw := Finset.card_nsmul_le_sum (guilty \ exempt) stake least (fun i _ => each i)
    rw [nsmul_eq_mul] at raw
    exact raw
  have cover : guilty ⊆ (guilty \ exempt) ∪ exempt := by
    intro i member
    by_cases spared : i ∈ exempt
    · exact Finset.mem_union_right _ spared
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨member, spared⟩)
  have natural := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have real : (guilty.card : ℝ) ≤ ((guilty \ exempt).card : ℝ) + (exempt.card : ℝ) := by
    exact_mod_cast natural
  have quorum : 2 * (q : ℝ) ≤ (n : ℝ) + (guilty.card : ℝ) := by exact_mod_cast many
  have bound : 2 * (q : ℝ) - (n : ℝ) - (exempt.card : ℝ) ≤ ((guilty \ exempt).card : ℝ) := by
    linarith
  have scaled := mul_le_mul_of_nonneg_left bound nonneg
  linarith

end Stakes

section ChainStakes
variable {n : ℕ} {V : Type} [DecidableEq V]

/-- A fork costs the validators outside any set at least `2q - n` less the size
of the set, times the least stake. -/
theorem fork_costs (q : ℕ) (votes : Fin n → Finset (Block V)) (stake : Fin n → ℝ)
    (least : ℝ) (each : ∀ i, least ≤ stake i) (nonneg : 0 ≤ least) (c d : Block V)
    (fc : Final q votes c) (fd : Final q votes d) (forward : ¬ c <:+ d)
    (backward : ¬ d <:+ c) (byzantine : Finset (Fin n)) :
    least * (2 * (q : ℝ) - (n : ℝ) - (byzantine.card : ℝ)) ≤
      ∑ i ∈ slashed (chainClock V) votes \ byzantine, stake i := by
  rcases final_chains_comparable q votes c d fc fd with continued | extended |
    ⟨guilty, many, convicted⟩
  · exact absurd continued forward
  · exact absurd extended backward
  · exact convicted_loss (chainClock V) votes stake least each nonneg q byzantine guilty many
      convicted

/-- A fork destroys at least `2q - n` times the least stake. -/
theorem fork_burns (q : ℕ) (votes : Fin n → Finset (Block V)) (stake : Fin n → ℝ)
    (least : ℝ) (each : ∀ i, least ≤ stake i) (nonneg : 0 ≤ least) (c d : Block V)
    (fc : Final q votes c) (fd : Final q votes d) (forward : ¬ c <:+ d)
    (backward : ¬ d <:+ c) :
    least * (2 * (q : ℝ) - (n : ℝ)) ≤ burned (chainClock V) votes stake := by
  have raw := fork_costs q votes stake least each nonneg c d fc fd forward backward ∅
  rw [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at raw
  exact raw

/-- A fork does not pay for the validators outside a set when what they gain
from it is below `2q - n` less the size of the set, times the least stake. -/
theorem fork_does_not_pay (q : ℕ) (votes : Fin n → Finset (Block V)) (stake : Fin n → ℝ)
    (least : ℝ) (each : ∀ i, least ≤ stake i) (nonneg : 0 ≤ least) (c d : Block V)
    (fc : Final q votes c) (fd : Final q votes d) (forward : ¬ c <:+ d)
    (backward : ¬ d <:+ c) (byzantine : Finset (Fin n)) (gain : ℝ)
    (small : gain < least * (2 * (q : ℝ) - (n : ℝ) - (byzantine.card : ℝ))) :
    gain - ∑ i ∈ slashed (chainClock V) votes \ byzantine, stake i < 0 := by
  have cost := fork_costs q votes stake least each nonneg c d fc fd forward backward byzantine
  linarith

/-- In the arena, a validator that follows the honest strategy keeps its stake,
whatever the others do and however long the execution. -/
theorem follower_keeps_stake (q : ℕ) (pos : 1 ≤ q) (θ : (arena n V).Types)
    (σ : (arena n V).Profile) (i : Fin n) (follow : σ i = honest q n V i) (t : ℕ)
    (h : (arena n V).Hist)
    (reached : h ∈ ((arena n V).run θ σ (environment n V) t).support) :
    i ∉ slashed (chainClock V) (History.current h).2 :=
  fun member => follower_never_slashable q pos θ σ i follow t h reached
    ((mem_slashed (chainClock V) (History.current h).2 i).mp member)

end ChainStakes
end Dovetail.Consensus.Accountable
