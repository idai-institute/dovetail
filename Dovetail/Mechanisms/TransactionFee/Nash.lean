import Dovetail.Mechanisms.TransactionFee.Arena

/-! Honest play is a Nash profile of the fee arena when the honest block fits.

A deviation is an arbitrary strategy, possibly randomised. Its payoff is
bounded by bounding the utility of every final state it can reach.

* If the producer follows the honest strategy, then whatever the users do, the
  block that stands at the end includes a transaction only if its bid covers
  the base fee and the cost: it is the honest block for the recorded bids, or
  the empty block if that does not fit. So no user gets more than its surplus.
* If the users follow the honest strategy, the recorded bids are the honest
  bids whatever the producer does in the first round, and whatever block it
  submits earns it no more than the honest block, which earns nothing.

With the honest block fitting, honest play gives each user its surplus and the
producer nothing, so no player gains by deviating. Nothing is claimed here
about joint deviations inside the arena, or about values for which the honest
block does not fit; `Boundaries` shows that honest bidding then fails. -/
noncomputable section
namespace Dovetail.Mechanisms.TransactionFee
open scoped BigOperators

variable {m : ℕ}

/-- The producer's honest reply to any recorded bids includes a transaction
only if its bid covers the base fee and the cost. -/
theorem reply_worthwhile (M : Market m) (recorded : Recorded M) (i : Fin m)
    (member : i ∈ (M.block (M.bids recorded) (some (honestBuilt M recorded))).included) :
    M.setting.base + M.setting.cost ≤ M.bids recorded i := by
  by_cases feasible :
      (honestBlock M.setting (M.bids recorded)).Feasible M.setting (M.bids recorded)
  · have same : M.block (M.bids recorded) (some (honestBuilt M recorded)) =
        honestBlock M.setting (M.bids recorded) := ite_eq_left feasible
    rw [same] at member
    exact honest_worthwhile M.setting (M.bids recorded) i member
  · have same : M.block (M.bids recorded) (some (honestBuilt M recorded)) = ⟨∅, 0⟩ :=
      ite_eq_right feasible
    rw [same] at member
    exact absurd member (Finset.notMem_empty i)

/-- Against an honest producer, no strategy gives a user more than its surplus,
whatever the other users do. -/
theorem user_deviation_bound (M : Market m) (θ : (arena M).Types) (j : Fin m)
    (user : j ≠ M.producer) (σ : (arena M).Profile)
    (producerHonest : σ M.producer = honest M M.producer) :
    ((context M).game θ (environment M) (environment_mem M)).payoff σ j ≤
      (surplus M.setting (M.values θ j) : ℝ) := by
  have upper : ∀ h ∈ ((arena M).run θ σ (environment M) 2).support,
      (worth M θ (History.current h) j : ℝ) ≤ (surplus M.setting (M.values θ j) : ℝ) := by
    intro h reached
    obtain ⟨first, second, _, secondSupport, final⟩ := two_rounds M θ σ h reached
    have possible := secondSupport M.producer
    rw [producerHonest] at possible
    have move : second M.producer =
        honestMove M M.producer (θ M.producer) (some (record M first)) :=
      (PMF.mem_support_pure_iff _ _).mp possible
    have chosen : honestMove M M.producer (θ M.producer) (some (record M first)) =
        Move.build (honestBuilt M (record M first)) := ite_eq_left rfl
    have built : submitted M second = honestBuilt M (record M first) := by
      show (second M.producer).blockOf = honestBuilt M (record M first)
      rw [move, chosen] <;> rfl
    have unfolded :
        worth M θ (some (record M first), some (honestBuilt M (record M first))) j =
        userUtility (M.values θ) (M.bids (record M first))
          (M.block (M.bids (record M first)) (some (honestBuilt M (record M first)))) j :=
      ite_eq_right user
    have bound : worth M θ (History.current h) j ≤ surplus M.setting (M.values θ j) := by
      rw [final, built, unfolded]
      exact user_bound M.setting (M.values θ) (M.bids (record M first)) _ j
        (reply_worthwhile M (record M first) j)
    exact_mod_cast bound
  exact Probability.expectation_upper ((arena M).run θ σ (environment M) 2)
    (fun h => (worth M θ (History.current h) j : ℝ))
    ((context M).integrable θ σ (environment M) (environment_mem M) j)
    (surplus M.setting (M.values θ j) : ℝ) upper

/-- Against honest users, no strategy gives the producer more than nothing. -/
theorem producer_deviation_bound (M : Market m) (θ : (arena M).Types)
    (σ : (arena M).Profile) (usersHonest : ∀ i, i ≠ M.producer → σ i = honest M i) :
    ((context M).game θ (environment M) (environment_mem M)).payoff σ M.producer ≤ 0 := by
  have upper : ∀ h ∈ ((arena M).run θ σ (environment M) 2).support,
      (worth M θ (History.current h) M.producer : ℝ) ≤ (0 : ℝ) := by
    intro h reached
    obtain ⟨first, second, firstSupport, _, final⟩ := two_rounds M θ σ h reached
    have same : M.bids (record M first) = honestAmounts M θ := by
      funext i
      by_cases isProducer : i = M.producer
      · have left : M.bids (record M first) i = -1 := ite_eq_left isProducer
        have right : honestAmounts M θ i = -1 := ite_eq_left isProducer
        rw [left, right]
      · have possible := firstSupport i
        rw [usersHonest i isProducer] at possible
        have raw : first i = honestMove M i (θ i) none :=
          (PMF.mem_support_pure_iff _ _).mp possible
        have chosen : honestMove M i (θ i) none = Move.bid (honestAmount M (θ i)) :=
          ite_eq_right isProducer
        have entry : record M first i = some (honestAmount M (θ i)) := by
          show (first i).bidOf = some (honestAmount M (θ i))
          rw [raw, chosen] <;> rfl
        have left : M.bids (record M first) i = amount M (record M first i) :=
          ite_eq_right isProducer
        have right : honestAmounts M θ i = amount M (honestRecord M θ i) :=
          ite_eq_right isProducer
        have target : honestRecord M θ i = some (honestAmount M (θ i)) :=
          ite_eq_right isProducer
        rw [left, entry, right, target]
    have unfolded :
        worth M θ (some (record M first), some (submitted M second)) M.producer =
        producerUtility M.setting (M.bids (record M first))
          (M.block (M.bids (record M first)) (some (submitted M second))) :=
      ite_eq_left rfl
    have bound : worth M θ (History.current h) M.producer ≤ 0 := by
      rw [final, unfolded, same]
      exact (producer_best M.setting (honestAmounts M θ) _).trans
        (le_of_eq (honest_earnings M θ))
    exact_mod_cast bound
  exact Probability.expectation_upper ((arena M).run θ σ (environment M) 2)
    (fun h => (worth M θ (History.current h) M.producer : ℝ))
    ((context M).integrable θ σ (environment M) (environment_mem M) M.producer)
    (0 : ℝ) upper

/-- If the honest block fits, honest play is a Nash profile of the arena's own
game: no user and not the producer gains by any strategy, randomised or not. -/
theorem honest_nash (M : Market m) (θ : (arena M).Types) (fits : Fits M θ) :
    ((context M).game θ (environment M) (environment_mem M)).Nash (honest M) := by
  intro j τ
  by_cases isProducer : j = M.producer
  · subst isProducer
    have usersHonest : ∀ i, i ≠ M.producer →
        ((context M).game θ (environment M) (environment_mem M)).change
          (honest M) M.producer τ i = honest M i := by
      intro i other
      first
        | exact @Function.update_of_ne _ _ _ _ _ other τ (honest M)
        | simp [StrategicGame.change, other]
    exact (producer_deviation_bound M θ _ usersHonest).trans
      (le_of_eq (honest_producer_payoff M θ fits).symm)
  · have producerHonest :
        ((context M).game θ (environment M) (environment_mem M)).change
          (honest M) j τ M.producer = honest M M.producer := by
      first
        | exact @Function.update_of_ne _ _ _ _ _ (Ne.symm isProducer) τ (honest M)
        | simp [StrategicGame.change, Ne.symm isProducer]
    exact (user_deviation_bound M θ j isProducer _ producerHonest).trans
      (le_of_eq (honest_user_payoff M θ j isProducer fits).symm)

end Dovetail.Mechanisms.TransactionFee
