import Dovetail.Mechanisms.SchellingOracle.Arena
import Dovetail.IndependentChange

/-! Voting for the target is a dominant strategy of the oracle's arena.

`Arena` bounds a voter's payoff when the others each cast a fixed vote. Here
the others may randomise, each in its own way.

The votes of one round are an independent draw, one vote from each voter's
strategy, so a voter's payoff is the expected pay over that draw. Changing one
voter's strategy leaves the joint law of the others' votes as it was. Since a
vote for the target pays at least as much as any other vote against every
fixed vote of the others, it pays at least as much in expectation against
every law of their votes.

So if the bribe is at least the reward plus the stake, always voting for the
target is a dominant strategy for every voter: whatever strategies the others
follow, and whatever strategy the voter compares it with, randomised or not.
The dominance is weak, as it is for fixed votes. -/
noncomputable section
namespace Dovetail.Mechanisms.SchellingOracle
open scoped BigOperators

variable {n : ℕ}

/-- The law of each voter's vote under a profile. -/
def laws (θ : (arena n).Types) (σ : (arena n).Profile) : (i : Fin n) → PMF Bool :=
  fun i => σ i (θ i) ()

/-- The history in which these votes were cast. -/
def voted (votes : Fin n → Bool) : (arena n).Hist :=
  History.advance (History.start none) () votes (some votes, [])

/-- The round is one independent draw of the votes. -/
theorem run_law (θ : (arena n).Types) (σ : (arena n).Profile) :
    (arena n).run θ σ (environment n) 1 = (independent (laws θ σ)).map voted := by
  show ((PMF.pure (none : Poll n)).map History.start).bind
    ((arena n).next θ σ (environment n)) = _
  rw [PMF.pure_map, PMF.pure_bind]
  show (PMF.pure ()).bind (fun e => (independent (fun i => σ i (θ i) ())).bind fun a =>
    (PMF.pure (proceed none a, ([] : List Unit))).map
      (History.advance (History.start (none : Poll n)) e a)) = _
  rw [PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  exact PMF.pure_map _ _

/-- A voter's payoff is its expected pay over the independent draw of the votes. -/
theorem payoff_sum (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile) (j : Fin n) :
    ((context s n).game θ (environment n) (environment_mem s n)).payoff σ j =
      ∑ votes : Fin n → Bool,
        ((independent (laws θ σ)) votes).toReal * voterPay s votes j := by
  have pushed : HasSum
      (fun h => (((arena n).run θ σ (environment n) 1) h).toReal *
        worth s (History.current h) j)
      (∑ votes : Fin n → Bool,
        ((independent (laws θ σ)) votes).toReal * voterPay s votes j) := by
    rw [run_law θ σ]
    exact Probability.map_fintype_hasSum (independent (laws θ σ)) voted
      (fun h => worth s (History.current h) j)
  exact pushed.tsum_eq

/-- Changing one voter's strategy changes that voter's law and no other. -/
theorem changed_laws (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile) (j : Fin n)
    (τ : (arena n).Strategy j) :
    laws θ (((context s n).game θ (environment n) (environment_mem s n)).change σ j τ) =
      Function.update (laws θ σ) j (τ (θ j) ()) := by
  funext i
  by_cases own : i = j
  · rw [own]
    have left :
        laws θ (((context s n).game θ (environment n) (environment_mem s n)).change σ j τ) j =
          τ (θ j) () := by
      show ((context s n).game θ (environment n) (environment_mem s n)).change σ j τ j
        (θ j) () = τ (θ j) ()
      rw [change_own s θ σ j τ]
    exact left.trans (Function.update_self j (τ (θ j) ()) (laws θ σ)).symm
  · have left :
        laws θ (((context s n).game θ (environment n) (environment_mem s n)).change σ j τ) i =
          laws θ σ i := by
      show ((context s n).game θ (environment n) (environment_mem s n)).change σ j τ i
        (θ i) () = σ i (θ i) ()
      rw [change_other s θ σ own τ]
    exact left.trans (Function.update_of_ne own (τ (θ j) ()) (laws θ σ)).symm

/-- Lying is dominant. If the bribe is at least the reward plus the stake,
always voting for the target is a dominant strategy: it does at least as well
as any strategy, randomised or not, whatever strategies the others follow. -/
theorem target_dominant_strategy (s : Setting) (θ : (arena n).Types) (j : Fin n)
    (large : s.reward + s.stake ≤ s.bribe) :
    ((context s n).game θ (environment n) (environment_mem s n)).Dominant j
      (insist n j s.target) := by
  intro σ τ
  have better : ∀ (votes : Fin n → Bool) (x : Bool),
      voterPay s (Function.update votes j x) j ≤
        voterPay s (Function.update votes j s.target) j := by
    intro votes x
    exact target_vote_dominant s (Function.update votes j x)
      (Function.update votes j s.target) j
      (fun i other => (Function.update_of_ne other x votes).trans
        (Function.update_of_ne other s.target votes).symm)
      (Function.update_self j s.target votes) large
  have compared := independent_best_action (laws θ σ) j (τ (θ j) ()) s.target
    (fun votes => voterPay s votes j) better
  rw [payoff_sum s θ _ j, payoff_sum s θ _ j, changed_laws s θ σ j τ,
    changed_laws s θ σ j (insist n j s.target)]
  exact compared

/-- At or above the threshold, always voting for the target is a profile of
dominant strategies, whatever the voters know. -/
theorem always_target_dominant (s : Setting) (θ : (arena n).Types)
    (large : s.reward + s.stake ≤ s.bribe) :
    ((context s n).game θ (environment n) (environment_mem s n)).DominantProfile
      (always n s.target) :=
  fun j => target_dominant_strategy s θ j large

end Dovetail.Mechanisms.SchellingOracle
