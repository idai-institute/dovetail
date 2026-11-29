import Dovetail.Mechanisms.SchellingOracle.Dominant
import Dovetail.Protocol.Verification

/-! Certificate for a Schelling-point oracle and the bribe that takes it over.

The certified model is one vote of five voters on a yes-or-no question, with a
reward of one for matching the result, a stake of one lost otherwise, and an
outside party that wants the answer no and has promised three to every voter
who votes no if the result is yes. The requirements quantify over every number
of voters and every reward, stake, target and bribe.

Below the threshold, a bribe of at most the reward plus the stake: no strategy
earns a voter more than the reward, so voting the truth is a Nash profile of
the arena's own game, and so is voting its opposite. The two pay every voter
the same, whatever the bribe.

At or above the threshold: always voting for the target is a dominant strategy
of the arena's own game, at least as good as any strategy whatever strategies
the others follow, randomised or not. Every voter voting for the target is a
Nash profile in which the briber pays nothing. Strictly above the threshold,
with at least three voters, honest voting is not a Nash profile when the briber
wants the wrong answer.

The briber pays nothing whenever the result is the target and at most half the
voters otherwise. A stake raises the bribe that must be promised and leaves the
bribe paid at zero.

One round, a yes-or-no question whose answer every voter knows, voters who
care only about their payment, and a promise that is believed and kept. Which
equilibrium voters settle on is not a theorem. -/
noncomputable section
namespace Dovetail.Examples.SchellingOracle
open Mechanisms.SchellingOracle
open scoped BigOperators

/-- The certified oracle: a reward of one, a stake of one, and a briber that
wants the answer no and has promised three. -/
def typical : Setting := ⟨1, 1, false, 3, by norm_num, by norm_num, by norm_num⟩

theorem typical_strict : typical.reward + typical.stake < typical.bribe := by
  show (1 : ℝ) + 1 < 3
  norm_num

abbrev model : Verification.Model 5 := ⟨arena 5, context typical 5, honest 5,
  "One vote of a Schelling-point oracle. Five voters each know the answer to a yes-or-no question and vote at once, none seeing another's vote. The result is yes if strictly more than half vote yes and no otherwise. A voter whose vote matches the result receives a reward of one; a voter whose vote does not match loses a stake of one. Nothing checks the votes against the true answer. An outside party wants the result no and has committed, in a way the voters believe, to pay three to every voter who votes no if the result is yes; if the result is no it pays nothing. A voter cares only about what it is paid. The honest strategy is to vote the answer one knows. Requirements that quantify over the number of voters, the reward, the stake, the target and the bribe hold for all of them; a bribe of zero is the oracle with no briber."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"semantics/honest-voters-earn-what-their-votes-pay",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types) (j : Fin n),
      ((context s n).game θ (environment n) (environment_mem s n)).payoff (honest n) j =
        voterPay s θ j⟩,
  ⟨"semantics/payoff-is-the-expected-pay-over-independent-votes",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile) (j : Fin n),
      ((context s n).game θ (environment n) (environment_mem s n)).payoff σ j =
        ∑ votes : Fin n → Bool,
          ((independent (laws θ σ)) votes).toReal * voterPay s votes j⟩,
  ⟨"semantics/vote-that-matches-the-result-earns-exactly-the-reward",
    ∀ (s : Setting) (n others : ℕ) (x : Bool), x = result n (ballots others x) →
      pay s n others x = s.reward⟩,
  ⟨"incentive/no-strategy-earns-more-than-the-reward-below-the-threshold",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile) (j : Fin n),
      s.bribe ≤ s.reward + s.stake →
      ((context s n).game θ (environment n) (environment_mem s n)).payoff σ j ≤ s.reward⟩,
  ⟨"incentive/truthful-voting-is-nash-below-the-threshold",
    ∀ (n : ℕ) (s : Setting) (truth : Bool), s.bribe ≤ s.reward + s.stake →
      ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).Nash
        (honest n)⟩,
  ⟨"incentive/untruthful-voting-is-nash-below-the-threshold",
    ∀ (n : ℕ) (s : Setting) (truth : Bool), s.bribe ≤ s.reward + s.stake →
      ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).Nash
        (contrary n)⟩,
  ⟨"incentive/truth-and-its-opposite-pay-every-voter-the-same",
    ∀ (n : ℕ) (s : Setting) (truth : Bool) (j : Fin n),
      ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).payoff
          (honest n) j =
        ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).payoff
          (contrary n) j⟩,
  ⟨"attack/target-vote-is-at-least-as-good-whatever-the-others-vote",
    ∀ (n : ℕ) (s : Setting) (votes votes' : Fin n → Bool) (i : Fin n),
      (∀ j, j ≠ i → votes j = votes' j) → votes' i = s.target →
      s.reward + s.stake ≤ s.bribe → voterPay s votes i ≤ voterPay s votes' i⟩,
  ⟨"attack/voting-for-the-target-is-dominant-at-or-above-the-threshold",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types), s.reward + s.stake ≤ s.bribe →
      ((context s n).game θ (environment n) (environment_mem s n)).DominantProfile
        (always n s.target)⟩,
  ⟨"attack/voting-for-the-target-is-nash-at-or-above-the-threshold",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types), s.reward + s.stake ≤ s.bribe →
      ((context s n).game θ (environment n) (environment_mem s n)).Nash
        (always n s.target)⟩,
  ⟨"attack/honest-voting-is-not-nash-above-the-threshold",
    ∀ (n : ℕ) (s : Setting) (truth : Bool), 3 ≤ n → s.target = !truth →
      s.reward + s.stake < s.bribe →
      ¬ ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).Nash
        (honest n)⟩,
  ⟨"attack/one-voter-switching-earns-the-bribe-less-the-stake",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types), 3 ≤ n → ∀ (σ : (arena n).Profile),
      (∀ i, σ i (θ i) () = PMF.pure (!s.target)) → ∀ j : Fin n,
      ((context s n).game θ (environment n) (environment_mem s n)).payoff
        (((context s n).game θ (environment n) (environment_mem s n)).change σ j
          (insist n j s.target)) j = -s.stake + s.bribe⟩,
  ⟨"cost/attack-costs-nothing-when-all-vote-for-the-target",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types) (h : (arena n).Hist),
      h ∈ ((arena n).run θ (always n s.target) (environment n) 1).support →
      ∃ votes : Fin n → Bool, History.current h = some votes ∧ cost s votes = 0⟩,
  ⟨"cost/briber-pays-nothing-whenever-the-result-is-the-target",
    ∀ (n : ℕ) (s : Setting) (votes : Fin n → Bool),
      result n (yesCount votes) = s.target → cost s votes = 0⟩,
  ⟨"cost/briber-pays-at-most-half-the-voters",
    ∀ (n : ℕ) (s : Setting) (votes : Fin n → Bool),
      cost s votes ≤ (n : ℝ) / 2 * s.bribe⟩,
  ⟨"stake/raises-the-bribe-promised-and-not-the-bribe-paid",
    ∀ (n : ℕ) (s : Setting) (θ : (arena n).Types), s.bribe = s.reward + s.stake →
      ((context s n).game θ (environment n) (environment_mem s n)).Nash
          (always n s.target) ∧
        cost s (fun _ : Fin n => s.target) = 0⟩,
  ⟨"instance/certified-oracle-honest-voting-is-not-nash",
    ¬ ((context typical 5).game (fun _ => true) (environment 5)
      (environment_mem typical 5)).Nash (honest 5)⟩,
  ⟨"instance/certified-oracle-voting-no-is-nash",
    ((context typical 5).game (fun _ => true) (environment 5)
      (environment_mem typical 5)).Nash (always 5 false)⟩]

abbrev bundle : Verification.Bundle 5 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ s θ j => honest_payoff s θ j
  · exact fun _ s θ σ j => payoff_sum s θ σ j
  · exact fun s n others x matched => pay_matched s n others x matched
  · exact fun _ s θ σ j small => payoff_le_reward s θ σ j small
  · exact fun _ s truth small => honest_nash s truth small
  · exact fun _ s truth small => contrary_nash s truth small
  · exact fun _ s truth j =>
      (agreed_payoff s (fun _ => truth) (honest _) truth (fun _ => rfl) j).trans
        (agreed_payoff s (fun _ => truth) (contrary _) (!truth) (fun _ => rfl) j).symm
  · exact fun _ s votes votes' i same own large =>
      target_vote_dominant s votes votes' i same own large
  · exact fun _ s θ large => always_target_dominant s θ large
  · exact fun _ s θ large => always_target_nash s θ large
  · exact fun _ s truth three wanted strict => honest_not_nash s truth three wanted strict
  · exact fun _ s θ three σ against j => switch_payoff s θ three σ against j
  · exact fun _ s θ h reached =>
      target_run_free s θ (always _ s.target) (fun _ => rfl) h reached
  · exact fun _ s votes success => cost_zero s votes success
  · exact fun _ s votes => cost_le s votes
  · exact fun _ s θ equal => ⟨always_target_nash s θ (le_of_eq equal.symm), target_cost s⟩
  · exact honest_not_nash typical true (show 3 ≤ 5 by norm_num) rfl typical_strict
  · exact always_target_nash typical (fun _ => true) (le_of_lt typical_strict)

end Dovetail.Examples.SchellingOracle
