import Dovetail.Examples.SelfishMining
import Dovetail.Consensus.Bitcoin.SelfishMiningDecision
import Dovetail.TapeExpectation
import Dovetail.OperationalContext
import Dovetail.Protocol.Verification
import Mathlib.Tactic.Linarith

/-! Certificate for selfish mining over three block discoveries.

The pool's utility is its excess over a proportional share of the main chain.
In the arena's own strategic game, honest mining has payoff zero and withholding
a block found in the first round has payoff equal to the cycle gain of
`Consensus.Bitcoin.SelfishMining`. Honest mining is therefore not a Nash profile
when the pool's share exceeds `(1 - γ) / (2 - γ)`.

The arena's result exhibits one deviation. Two further groups of requirements
are at the level of the mathematics, not of the arena.

A patient pool goes on withholding once it is two blocks ahead, for a limited
number of further discoveries. Some limit gives it a positive gain exactly when
its share exceeds `(1 - γ) / (3 - 2γ)`.

In a decision problem where the pool chooses when to publish, no policy has a
positive expected excess at any horizon exactly when the share is at or below
that lower threshold, so there honest mining is a best policy. The pool's
answers to honest discoveries are fixed in that problem; strategies that mine
on a branch that has fallen behind are outside it, and the lower threshold is
not claimed to be the lowest for every strategy.

Discoveries are independent, difficulty is fixed, there is one pool, and the
tie-breaking fraction `γ` is a parameter. -/
noncomputable section
namespace Dovetail.Examples.SelfishMining
open Consensus.Bitcoin.SelfishMining

/-- The pool's excess over a proportional share, from the final table. -/
def utility (s : Setting) (t : Table) : ℝ := tally s.share t.pool.val t.honest.val

/-- For every setting and every final table, the pool's excess over a proportional share is at
most six in absolute value. -/
theorem utility_bounded (s : Setting) (t : Table) : |utility s t| ≤ 6 := by
  have hp : (t.pool.val : ℝ) ≤ 3 := by
    have h : t.pool.val ≤ 3 := by
      have := t.pool.isLt
      omega
    exact_mod_cast h
  have hh : (t.honest.val : ℝ) ≤ 3 := by
    have h : t.honest.val ≤ 3 := by
      have := t.honest.isLt
      omega
    exact_mod_cast h
  have hp0 : (0 : ℝ) ≤ (t.pool.val : ℝ) := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ (t.honest.val : ℝ) := Nat.cast_nonneg _
  have lower := mul_nonneg s.share_nonneg (add_nonneg hp0 hh0)
  have upper := mul_le_mul_of_nonneg_right s.share_le_one (add_nonneg hp0 hh0)
  show |(t.pool.val : ℝ) - s.share * ((t.pool.val : ℝ) + (t.honest.val : ℝ))| ≤ 6
  rw [abs_le]
  constructor <;> linarith

def context (s : Setting) : OperationalContext (arena s) where
  prior := PMF.pure (fun _ => ())
  environments := {environment s}
  environments_nonempty := ⟨environment s, rfl⟩
  horizon := 3
  utility := fun _ h _ => utility s (History.current h)
  outside := fun _ _ => 0
  integrable := fun θ σ η _ _ =>
    Probability.bounded_summable ((arena s).run θ σ η 3)
      (fun h => utility s (History.current h)) 6
      (fun h => utility_bounded s (History.current h))

/-- The environment of a setting is one of the environments of the setting's operational context. -/
theorem environment_mem (s : Setting) : environment s ∈ (context s).environments := rfl

/-- The payoff of a deterministic policy in the arena's game is a finite sum
over the tape. -/
theorem payoff_policy (s : Setting) (choose : Sight → Bool) (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (policy s choose) 0 =
      ∑ x, weight s.share s.tie x * utility s (play choose x) := by
  show ∑' h, (((arena s).run θ (policy s choose) (environment s) 3) h).toReal *
      utility s (History.current h) = _
  rw [run_policy s choose θ]
  refine (Probability.map_fintype_hasSum s.tapeLaw
    (fun tape => after s choose (after s choose (after s choose (History.start (deal tape)))))
    (fun h => utility s (History.current h))).tsum_eq.trans ?_
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show (law s.share_nonneg s.share_le_one s.tie_nonneg s.tie_le_one x).toReal *
      utility s (History.current
        (after s choose (after s choose (after s choose (History.start (deal x)))))) =
    weight s.share s.tie x * utility s (play choose x)
  rw [final_table s choose x, law_toReal]

/-- On every tape, the pool's excess from honest mining in the arena is the excess computed from
the block counts of honest mining on that tape. -/
theorem publish_utility (s : Setting) (x : Draws) :
    utility s (play publish x) = tally s.share (publishPool x) (publishHonest x) := by
  have h := Prod.mk.inj (publish_play x)
  show tally s.share (play publish x).pool.val (play publish x).honest.val = _
  rw [h.1, h.2]

/-- On every tape, the pool's excess from withholding the first block in the arena is the excess
computed from the block counts of that strategy on that tape. -/
theorem withhold_utility (s : Setting) (x : Draws) :
    utility s (play withholdFirst x) = tally s.share (withholdPool x) (withholdHonest x) := by
  have h := Prod.mk.inj (withhold_play x)
  show tally s.share (play withholdFirst x).pool.val (play withholdFirst x).honest.val = _
  rw [h.1, h.2]

/-- Honest mining earns exactly a proportional share. -/
theorem honest_payoff (s : Setting) (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (policy s publish) 0 = 0 := by
  rw [payoff_policy s publish θ]
  have same : ∀ x ∈ (Finset.univ : Finset Draws),
      weight s.share s.tie x * utility s (play publish x) =
        weight s.share s.tie x * tally s.share (publishPool x) (publishHonest x) :=
    fun x _ => by rw [publish_utility s x]
  rw [Finset.sum_congr rfl same]
  exact publish_tally_sum s.share s.tie

/-- Withholding a block found in the first round earns the cycle gain. -/
theorem withhold_payoff (s : Setting) (θ : (arena s).Types) :
    ((context s).game θ (environment s) (environment_mem s)).payoff (policy s withholdFirst) 0 =
      gain s.share s.tie := by
  rw [payoff_policy s withholdFirst θ]
  have same : ∀ x ∈ (Finset.univ : Finset Draws),
      weight s.share s.tie x * utility s (play withholdFirst x) =
        weight s.share s.tie x * tally s.share (withholdPool x) (withholdHonest x) :=
    fun x _ => by rw [withhold_utility s x]
  rw [Finset.sum_congr rfl same]
  exact withhold_tally_sum s.share s.tie

/-- With a positive gain, honest mining is not a Nash profile of the arena's game. -/
theorem honest_not_nash (s : Setting) (θ : (arena s).Types)
    (profitable : 0 < gain s.share s.tie) :
    ¬ ((context s).game θ (environment s) (environment_mem s)).Nash (policy s publish) := by
  intro nash
  have same : ((context s).game θ (environment s) (environment_mem s)).change
      (policy s publish) 0 (policy s withholdFirst 0) = policy s withholdFirst := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [StrategicGame.change]
  have bound := nash 0 (policy s withholdFirst 0)
  rw [same] at bound
  have deviating := withhold_payoff s θ
  have following := honest_payoff s θ
  linarith

/-- Honest mining is not a Nash profile when the pool's share is above the threshold. -/
theorem honest_not_nash_above (s : Setting) (θ : (arena s).Types) (below_one : s.share < 1)
    (above : (1 - s.tie) / (2 - s.tie) < s.share) :
    ¬ ((context s).game θ (environment s) (environment_mem s)).Nash (policy s publish) := by
  have nonneg : 0 ≤ (1 - s.tie) / (2 - s.tie) :=
    div_nonneg (by linarith [s.tie_le_one]) (by linarith [s.tie_le_one])
  have positive : 0 < s.share := lt_of_le_of_lt nonneg above
  exact honest_not_nash s θ ((gain_pos_iff positive below_one s.tie_le_one).mpr above)

/-- The certified instance: the pool holds two fifths of the hash power and half
of the honest miners extend its branch in a tie. The threshold is one third. -/
def typical : Setting := ⟨2 / 5, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- On the certified instance, with a share of two fifths and a tie-breaking fraction of one
half, honest mining is not a Nash profile of the arena's game, whatever the types. -/
theorem typical_not_nash (θ : (arena typical).Types) :
    ¬ ((context typical).game θ (environment typical) (environment_mem typical)).Nash
      (policy typical publish) := by
  refine honest_not_nash_above typical θ ?_ ?_
  · show (2 / 5 : ℝ) < 1
    norm_num
  · show (1 - 1 / 2 : ℝ) / (2 - 1 / 2) < 2 / 5
    norm_num

abbrev model : Verification.Model 1 := ⟨arena typical, context typical, policy typical publish,
  "One mining pool against miners who follow the protocol, over three block discoveries. Each discovery goes to the pool with probability equal to its share of hash power, independently; when two branches of equal length compete, an honest discovery extends the pool's branch with a fixed probability. The discoveries are a tape drawn at the start and hidden from the pool. The pool keeps at most one block withheld. A block still withheld, or a tie still open, at the end counts for nobody. Utility is the pool's main-chain blocks minus its hash share times the main-chain length. Difficulty is fixed; reading the utility as revenue per unit time relies on difficulty adjustment, which is not modelled. The certified instance has share 2/5 and tie-breaking fraction 1/2; requirements that quantify over settings hold for every share and fraction in the unit interval."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"semantics/execution-is-a-function-of-the-tape",
    ∀ (s : Setting) (choose : Sight → Bool) (θ : (arena s).Types),
      (arena s).run θ (policy s choose) (environment s) 3 =
        s.tapeLaw.map (fun tape =>
          after s choose (after s choose (after s choose (History.start (deal tape)))))⟩,
  ⟨"semantics/payoff-is-expected-excess-over-the-tape",
    ∀ (s : Setting) (choose : Sight → Bool) (θ : (arena s).Types),
      ((context s).game θ (environment s) (environment_mem s)).payoff (policy s choose) 0 =
        ∑ x, weight s.share s.tie x * utility s (play choose x)⟩,
  ⟨"incentive/honest-mining-earns-proportional-share",
    ∀ (s : Setting) (θ : (arena s).Types),
      ((context s).game θ (environment s) (environment_mem s)).payoff (policy s publish) 0 = 0⟩,
  ⟨"incentive/withholding-first-block-earns-cycle-gain",
    ∀ (s : Setting) (θ : (arena s).Types),
      ((context s).game θ (environment s) (environment_mem s)).payoff
        (policy s withholdFirst) 0 = gain s.share s.tie⟩,
  ⟨"incentive/honest-mining-not-nash-above-threshold",
    ∀ (s : Setting) (θ : (arena s).Types), s.share < 1 →
      (1 - s.tie) / (2 - s.tie) < s.share →
      ¬ ((context s).game θ (environment s) (environment_mem s)).Nash (policy s publish)⟩,
  ⟨"instance/certified-setting-is-above-threshold",
    ∀ θ : (arena typical).Types,
      ¬ ((context typical).game θ (environment typical) (environment_mem typical)).Nash
        (policy typical publish)⟩,
  ⟨"threshold/gain-positive-iff-share-above-threshold",
    ∀ α γ : ℝ, 0 < α → α < 1 → γ ≤ 1 → (0 < gain α γ ↔ (1 - γ) / (2 - γ) < α)⟩,
  ⟨"boundary/this-deviation-does-not-pay-at-or-below-threshold",
    ∀ α γ : ℝ, 0 < α → α < 1 → γ ≤ 1 → (gain α γ ≤ 0 ↔ α ≤ (1 - γ) / (2 - γ))⟩,
  ⟨"threshold/full-tie-breaking-any-share-profits",
    ∀ α : ℝ, 0 < α → α < 1 → 0 < gain α 1⟩,
  ⟨"threshold/no-tie-breaking-needs-majority",
    ∀ α : ℝ, 0 < α → α < 1 → (0 < gain α 0 ↔ 1 / 2 < α)⟩,
  ⟨"interpretation/gain-positive-iff-expected-chain-share-exceeds-hash-share",
    ∀ α γ : ℝ, 0 < α → α < 1 → 0 ≤ γ → γ ≤ 1 →
      (α < attackerExpected α γ / (attackerExpected α γ + honestExpected α γ) ↔
        0 < gain α γ)⟩,
  ⟨"patience/no-further-discovery-is-the-withhold-one-cycle",
    ∀ α γ : ℝ, patientGain α γ 0 = gain α γ⟩,
  ⟨"patience/gain-never-falls-with-more-discoveries-allowed",
    ∀ α γ : ℝ, 0 ≤ α → α ≤ 1 → ∀ n : ℕ, patientGain α γ n ≤ patientGain α γ (n + 1)⟩,
  ⟨"threshold/patient-pool-profits-iff-share-above-lower-threshold",
    ∀ α γ : ℝ, 0 < α → α < 1 / 2 → γ ≤ 1 →
      ((∃ n, 0 < patientGain α γ n) ↔ (1 - γ) / (3 - 2 * γ) < α)⟩,
  ⟨"threshold/no-tie-breaking-patient-pool-needs-a-third",
    ∀ α : ℝ, 0 < α → α < 1 / 2 → ((∃ n, 0 < patientGain α 0 n) ↔ 1 / 3 < α)⟩,
  ⟨"decision/patient-policy-is-worth-the-patient-gain",
    ∀ (o : Odds) (K n : ℕ), n + 1 ≤ K →
      worth o K (patient K) (n + 2) Position.start = patientGain o.share o.tie n⟩,
  ⟨"decision/honest-mining-is-worth-zero",
    ∀ (o : Odds) (K n : ℕ), worth o K (publishAlways K) n Position.start = 0⟩,
  ⟨"decision/no-policy-gains-at-or-below-lower-threshold",
    ∀ (o : Odds), o.share < 1 / 2 → o.share * (3 - 2 * o.tie) ≤ 1 - o.tie →
      ∀ (K : ℕ) (π : (problem o K).Policy) (n : ℕ),
        (problem o K).value π n Position.start ≤ 0⟩,
  ⟨"decision/honest-mining-is-best-iff-share-at-or-below-lower-threshold",
    ∀ (o : Odds), 0 < o.share → o.share < 1 / 2 →
      ((∀ (K : ℕ) (π : (problem o K).Policy) (n : ℕ),
          (problem o K).value π n Position.start ≤ 0) ↔
        o.share * (3 - 2 * o.tie) ≤ 1 - o.tie)⟩,
  ⟨"instance/three-tenths-loses-at-two-blocks-and-gains-with-one-more-discovery",
    gain (3 / 10) (1 / 2) < 0 ∧ 0 < patientGain (3 / 10) (1 / 2) 1⟩,
  ⟨"instance/twenty-seven-hundredths-gains-only-with-three-more-discoveries",
    patientGain (27 / 100) (1 / 2) 1 < 0 ∧ patientGain (27 / 100) (1 / 2) 2 < 0 ∧
      0 < patientGain (27 / 100) (1 / 2) 3⟩]

abbrev bundle : Verification.Bundle 1 := ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

/-- Every named requirement of the selfish mining bundle holds for its model. -/
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run_policy
  · exact payoff_policy
  · exact honest_payoff
  · exact withhold_payoff
  · exact honest_not_nash_above
  · exact typical_not_nash
  · exact fun _ _ => gain_pos_iff
  · exact fun _ _ => gain_nonpos_iff
  · exact fun _ => gain_pos_full_tie
  · exact fun _ => gain_pos_iff_majority
  · exact fun _ _ => share_gt_iff
  · exact patientGain_zero
  · exact fun _ γ h0 h1 n => patientGain_mono γ h0 h1 n
  · exact fun _ _ => patient_pos_iff
  · exact fun _ => patient_pos_iff_third
  · exact patient_worth
  · exact honest_worth
  · exact no_policy_gains
  · exact no_gain_iff
  · exact patient_instance
  · exact patient_instance_three

end Dovetail.Examples.SelfishMining
