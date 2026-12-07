import Dovetail.Finance.Swap.Arena

/-! When completing a hashed timelock swap is an equilibrium, and when it is not.

* If on every price path the initiator's premium price is at least the rate
  less the collateral, and the price is at most the participant's premium rate,
  honest play is a Nash profile of the arena's own game. Deviations are
  arbitrary strategies, randomised or not; each is bounded, price path by price
  path, through the states it can reach against the other player's honest play.
* If a fall is possible and the lowest price is below that range, honest play is
  not a Nash profile: the initiator does strictly better by walking away after
  two falls.
* If a rise is possible and the expected price after a rise is above the
  participant's premium rate, honest play is not a Nash profile: the participant
  does strictly better by not locking after a rise.

Between the participant's two conditions, the price never above its premium
rate and the expected price after a rise not above it, nothing is proved here. -/
noncomputable section
namespace Dovetail.Finance.Swap
open scoped BigOperators
set_option maxRecDepth 8192

/-- With the participant honest, the initiator either completes or walks away,
and walking away is no better when its premium price covers the rate less the
collateral. -/
theorem initiator_bound (t : Terms) (P : ℝ) (shown : Bool)
    (lower : t.rate - t.collateral ≤ (1 + t.initiatorPremium) * P) :
    initiatorPayoff t P ⟨true, shown, shown⟩ ≤ initiatorPayoff t P completed := by
  cases shown
  · show initiatorPayoff t P abandoned ≤ initiatorPayoff t P completed
    rw [initiator_abandoned, initiator_completed]
    exact lower
  · exact le_refl _

/-- With the initiator honest, the secret is shown exactly when the participant
locks, and nothing the participant does beats completing when the price is at
most its premium rate. -/
theorem participant_bound (t : Terms) (P : ℝ) (lock use : Bool)
    (upper : P ≤ (1 + t.participantPremium) * t.rate) :
    participantPayoff t P ⟨lock, lock, use⟩ ≤ participantPayoff t P completed := by
  have nonneg : 0 ≤ (1 + t.participantPremium) * t.rate :=
    mul_nonneg (by linarith [t.participantPremium_nonneg]) t.rate_nonneg
  rw [participant_completed]
  cases lock <;> cases use
  · show P + (0 : ℝ) + 0 ≤ (1 + t.participantPremium) * t.rate
    linarith
  · show P + (0 : ℝ) + 0 ≤ (1 + t.participantPremium) * t.rate
    linarith
  · show (0 : ℝ) + 0 + 0 ≤ (1 + t.participantPremium) * t.rate
    linarith
  · show (0 : ℝ) + (1 + t.participantPremium) * t.rate + 0 ≤
      (1 + t.participantPremium) * t.rate
    linarith

/-- After three rounds from any deal, whatever was played, the initiator's payoff is that of the
outcome fixed by the participant's first move, the initiator's second and the participant's
third. -/
theorem worth_initiator_final (s : Setting) (x : Moves) (first second third : Fin 2 → Bool) :
    worth s (advance (advance (advance (deal x) first) second) third) 0 =
      initiatorPayoff s.terms (price s.market x) ⟨first 1, second 0, third 1⟩ :=
  ite_eq_left rfl

/-- After three rounds from any deal, whatever was played, the participant's payoff is that of
the outcome fixed by its own first move, the initiator's second and its own third. -/
theorem worth_participant_final (s : Setting) (x : Moves)
    (first second third : Fin 2 → Bool) :
    worth s (advance (advance (advance (deal x) first) second) third) 1 =
      participantPayoff s.terms (price s.market x) ⟨first 1, second 0, third 1⟩ :=
  ite_eq_right (by decide)

/-- A bound on a player's utility in every state reachable from each pair of
price moves bounds its payoff by the expectation of that bound. -/
theorem deviation_bound (s : Setting) (θ : (arena s).Types) (σ : (arena s).Profile)
    (i : Fin 2) (w : Moves → ℝ)
    (pointwise : ∀ x h, h ∈ (continued s θ σ x).support →
      worth s (History.current h) i ≤ w x) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ i ≤
      expect s.market w := by
  have each : ∀ x : Moves, Summable
      (fun h => ((continued s θ σ x) h).toReal * worth s (History.current h) i) := fun x =>
    Probability.bounded_summable (continued s θ σ x)
      (fun h => worth s (History.current h) i) (ceiling s i)
      (fun h => worth_bounded s i (History.current h))
  have below : ∀ x : Moves, Probability.expectation (continued s θ σ x)
      (fun h => worth s (History.current h) i) (each x) ≤ w x := fun x =>
    Probability.expectation_upper (continued s θ σ x)
      (fun h => worth s (History.current h) i) (each x) (w x) (pointwise x)
  have whole : Summable (fun h =>
      (((law s.market).bind (continued s θ σ)) h).toReal *
        worth s (History.current h) i) :=
    Probability.bounded_summable ((law s.market).bind (continued s θ σ))
      (fun h => worth s (History.current h) i) (ceiling s i)
      (fun h => worth_bounded s i (History.current h))
  have mixture := Probability.expectation_bind_fintype_le (law s.market)
    (continued s θ σ) (fun h => worth s (History.current h) i) w whole each below
  have left : ((context s).game θ (environment s) (environment_mem s)).payoff σ i ≤
      ∑ x, ((law s.market) x).toReal * w x := by
    show ∑' h, (((arena s).run θ σ (environment s) 3) h).toReal *
      worth s (History.current h) i ≤ _
    rw [run_split s θ σ]
    exact mixture
  have same : ∑ x, ((law s.market) x).toReal * w x = ∑ x, weight s.market x * w x :=
    Finset.sum_congr rfl (fun x _ => by rw [law_toReal])
  exact left.trans (le_of_eq same)

/-- Against an honest participant, no strategy gives the initiator more than
honest play when its premium price covers the rate less the collateral on
every path. -/
theorem initiator_deviation_bound (s : Setting) (θ : (arena s).Types)
    (σ : (arena s).Profile) (participantHonest : σ 1 = honest s 1)
    (lower : ∀ x, s.terms.rate - s.terms.collateral ≤
      (1 + s.terms.initiatorPremium) * price s.market x) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ 0 ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) 0 := by
  have pointwise : ∀ x h, h ∈ (continued s θ σ x).support →
      worth s (History.current h) 0 ≤ worth s (play honestMove x) 0 := by
    intro x h reached
    obtain ⟨first, second, third, firstSupport, _, thirdSupport, final⟩ :=
      continued_support s θ σ x h reached
    have locks : first 1 = true := by
      have possible := firstSupport 1
      rw [participantHonest] at possible
      exact (PMF.mem_support_pure_iff _ _).mp possible
    have uses : third 1 = second 0 := by
      have possible := thirdSupport 1
      rw [participantHonest] at possible
      exact (PMF.mem_support_pure_iff _ _).mp possible
    rw [final, worth_initiator_final, locks, uses, honest_worth_initiator]
    exact initiator_bound s.terms (price s.market x) (second 0) (lower x)
  have bound := deviation_bound s θ σ 0 (fun x => worth s (play honestMove x) 0) pointwise
  have honestValue := pure_payoff s θ (honest s) honestMove (fun _ => rfl) 0
  exact bound.trans (le_of_eq honestValue.symm)

/-- Against an honest initiator, no strategy gives the participant more than
honest play when the price is at most its premium rate on every path. -/
theorem participant_deviation_bound (s : Setting) (θ : (arena s).Types)
    (σ : (arena s).Profile) (initiatorHonest : σ 0 = honest s 0)
    (upper : ∀ x, price s.market x ≤ (1 + s.terms.participantPremium) * s.terms.rate) :
    ((context s).game θ (environment s) (environment_mem s)).payoff σ 1 ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) 1 := by
  have pointwise : ∀ x h, h ∈ (continued s θ σ x).support →
      worth s (History.current h) 1 ≤ worth s (play honestMove x) 1 := by
    intro x h reached
    obtain ⟨first, second, third, _, secondSupport, _, final⟩ :=
      continued_support s θ σ x h reached
    have shows : second 0 = first 1 := by
      have possible := secondSupport 0
      rw [initiatorHonest] at possible
      exact (PMF.mem_support_pure_iff _ _).mp possible
    rw [final, worth_participant_final, shows, honest_worth_participant]
    exact participant_bound s.terms (price s.market x) (first 1) (third 1) (upper x)
  have bound := deviation_bound s θ σ 1 (fun x => worth s (play honestMove x) 1) pointwise
  have honestValue := pure_payoff s θ (honest s) honestMove (fun _ => rfl) 1
  exact bound.trans (le_of_eq honestValue.symm)

/-- Changing one player's strategy leaves that player with the new strategy. -/
theorem change_own (s : Setting) (θ : (arena s).Types) (i : Fin 2)
    (τ : (arena s).Strategy i) :
    ((context s).game θ (environment s) (environment_mem s)).change (honest s) i τ i = τ := by
  first
    | exact @Function.update_self _ _ _ i τ (honest s)
    | simp [StrategicGame.change]

/-- Changing one player's strategy leaves the other player honest. -/
theorem change_other (s : Setting) (θ : (arena s).Types) {i j : Fin 2} (other : j ≠ i)
    (τ : (arena s).Strategy i) :
    ((context s).game θ (environment s) (environment_mem s)).change (honest s) i τ j =
      honest s j := by
  first
    | exact @Function.update_of_ne _ _ _ _ _ other τ (honest s)
    | simp [StrategicGame.change, other]

/-- In the range, honest play is a Nash profile: if on every price path the
initiator's premium price is at least the rate less the collateral and the
price is at most the participant's premium rate, neither player gains by any
strategy, randomised or not. -/
theorem honest_nash (s : Setting) (θ : (arena s).Types)
    (lower : ∀ x, s.terms.rate - s.terms.collateral ≤
      (1 + s.terms.initiatorPremium) * price s.market x)
    (upper : ∀ x, price s.market x ≤ (1 + s.terms.participantPremium) * s.terms.rate) :
    ((context s).game θ (environment s) (environment_mem s)).Nash (honest s) := by
  have both : ∀ i : Fin 2, ∀ τ : (arena s).Strategy i,
      ((context s).game θ (environment s) (environment_mem s)).payoff
        (((context s).game θ (environment s) (environment_mem s)).change (honest s) i τ) i ≤
      ((context s).game θ (environment s) (environment_mem s)).payoff (honest s) i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · intro τ
      exact initiator_deviation_bound s θ _
        (change_other s θ (show (1 : Fin 2) ≠ 0 by decide) τ) lower
    · intro τ
      exact participant_deviation_bound s θ _
        (change_other s θ (show (0 : Fin 2) ≠ 1 by decide) τ) upper
  exact both

/-- The initiator's rule when it walks away after two falls. -/
def walkRule : Sight → Bool
  | (round, first, second, locked, _, _) =>
    decide (round = 1) && locked && (first || second)

def walkMove (j : Fin 2) : Sight → Bool := if j = 0 then walkRule else honestMove 1

/-- The board reached on each price path when the initiator walks away after two falls and the
participant plays honestly: the token is locked, and the secret is shown and used exactly when
some move was a rise. -/
theorem walk_play : ∀ x : Moves, play walkMove x = (x, 3, true, x.1 || x.2, x.1 || x.2) := by
  decide +kernel

/-- On every price path, an initiator that walks away after two falls, against an honest
participant, has the payoff of the outcome `walk` at the final price. -/
theorem walk_worth (s : Setting) (x : Moves) :
    worth s (play walkMove x) 0 = initiatorPayoff s.terms (price s.market x) (walk x) := by
  rw [walk_play x]
  obtain ⟨first, second⟩ := x
  cases first <;> cases second <;> exact ite_eq_left rfl

/-- The initiator's option breaks the equilibrium. If a fall is possible and
the lowest price is below the range, honest play is not a Nash profile. -/
theorem initiator_option_breaks (s : Setting) (θ : (arena s).Types)
    (canFall : s.market.chance < 1)
    (below : (1 + s.terms.initiatorPremium) *
        (s.market.start * s.market.down * s.market.down) <
      s.terms.rate - s.terms.collateral) :
    ¬ ((context s).game θ (environment s) (environment_mem s)).Nash (honest s) := by
  intro nash
  have bound := nash 0 (pureProfile s walkMove 0)
  have follows : ∀ j : Fin 2,
      ((context s).game θ (environment s) (environment_mem s)).change (honest s) 0
        (pureProfile s walkMove 0) j = pureProfile s walkMove j := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact change_own s θ 0 (pureProfile s walkMove 0)
    · exact change_other s θ (show (1 : Fin 2) ≠ 0 by decide) (pureProfile s walkMove 0)
  have deviating := (pure_payoff s θ _ walkMove follows 0).trans
    (congrArg (expect s.market) (funext (walk_worth s)))
  have following := (pure_payoff s θ (honest s) honestMove (fun _ => rfl) 0).trans
    (congrArg (expect s.market) (funext (honest_worth_initiator s)))
  have gain := walk_gain s.market s.terms canFall below
  rw [deviating, following] at bound
  exact absurd bound (not_le.mpr gain)

/-- The participant's rule when it does not lock after a first rise. -/
def refuseRule : Sight → Bool
  | (round, first, _, _, revealed, _) =>
    (decide (round = 0) && !first) || (decide (round = 2) && revealed)

def refuseMove (j : Fin 2) : Sight → Bool := if j = 0 then honestMove 0 else refuseRule

/-- The board reached on each price path when the participant does not lock after a rise and the
initiator plays honestly: the token is locked, and the secret shown and used, exactly when the
first move was a fall. -/
theorem refuse_play : ∀ x : Moves, play refuseMove x = (x, 3, !x.1, !x.1, !x.1) := by
  decide +kernel

/-- On every price path, a participant that does not lock after a rise, against an honest
initiator, has the payoff of the outcome `refuse` at the final price. -/
theorem refuse_worth (s : Setting) (x : Moves) :
    worth s (play refuseMove x) 1 =
      participantPayoff s.terms (price s.market x) (refuse x) := by
  rw [refuse_play x]
  obtain ⟨first, second⟩ := x
  cases first <;> cases second <;> exact ite_eq_right (by decide)

/-- The participant's option breaks the equilibrium. If a rise is possible and
the expected price after a rise is above the participant's premium rate, honest
play is not a Nash profile. -/
theorem participant_option_breaks (s : Setting) (θ : (arena s).Types)
    (canRise : 0 < s.market.chance)
    (above : (1 + s.terms.participantPremium) * s.terms.rate <
      s.market.start * s.market.up * drift s.market) :
    ¬ ((context s).game θ (environment s) (environment_mem s)).Nash (honest s) := by
  intro nash
  have bound := nash 1 (pureProfile s refuseMove 1)
  have follows : ∀ j : Fin 2,
      ((context s).game θ (environment s) (environment_mem s)).change (honest s) 1
        (pureProfile s refuseMove 1) j = pureProfile s refuseMove j := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact change_other s θ (show (0 : Fin 2) ≠ 1 by decide) (pureProfile s refuseMove 1)
    · exact change_own s θ 1 (pureProfile s refuseMove 1)
  have deviating := (pure_payoff s θ _ refuseMove follows 1).trans
    (congrArg (expect s.market) (funext (refuse_worth s)))
  have following := (pure_payoff s θ (honest s) honestMove (fun _ => rfl) 1).trans
    (congrArg (expect s.market) (funext (honest_worth_participant s)))
  have gain := refuse_gain s.market s.terms canRise above
  rw [deviating, following] at bound
  exact absurd bound (not_le.mpr gain)

end Dovetail.Finance.Swap
