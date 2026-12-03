import Dovetail.Mechanisms.SchellingOracle.Dominant
import Dovetail.Mechanisms.SchellingOracle.Contest
import Dovetail.Mechanisms.SchellingOracle.Lending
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

The remaining requirements are about variants, each stated on payoffs as
functions of the votes and not on the arena's game.

Rules: the dominance of the target and the free attack hold for any rule that
turns reports of any kind into a result, any reward that includes exact
matches, and any stake within a bound. Agreement on any value is stable below
the threshold and left for the target above it whenever one voter cannot move
the result and a lone dissenter is not rewarded. The median of three reported
numbers with an exact reward is such a rule, and so is the certified majority.
A reward for reports near the result lets any bribe move a voter. A larger
required majority changes only what the briber must be able to pay.

Voters who value a true result: lying is no longer dominant, because a voter
whose vote decides prefers the truth whatever the bribe. Everything else
stands for every value.

A counter-bribe of at most the reward plus the stake changes nothing. With both
promises above it neither unanimous vote is stable, and at most one of the two
sides pays.

The briber keeps its whole gain when the result is the target, so any gain
makes the promise worth making. A lender that takes the result as a price
gives such a gain: with the false result the borrower takes 600 from it.

One round, voters who all know the answer, and a promise that is believed and
kept. Sealed reports, beliefs about whether one's vote decides, and who moves
first in a contest are not modelled. Which equilibrium voters settle on is not
a theorem. -/
noncomputable section
namespace Dovetail.Examples.SchellingOracle
open Mechanisms.SchellingOracle
open scoped BigOperators

/-- The certified oracle: a reward of one, a stake of one, and a briber that
wants the answer no and has promised three. -/
def typical : Setting := ⟨1, 1, false, 3, by norm_num, by norm_num, by norm_num⟩

/-- On the certified oracle the promised bribe exceeds the reward plus the stake. -/
theorem typical_strict : typical.reward + typical.stake < typical.bribe := by
  show (1 : ℝ) + 1 < 3
  norm_num

abbrev model : Verification.Model 5 := ⟨arena 5, context typical 5, honest 5,
  "One vote of a Schelling-point oracle. Five voters each know the answer to a yes-or-no question and vote at once, none seeing another's vote. The result is yes if strictly more than half vote yes and no otherwise. A voter whose vote matches the result receives a reward of one; a voter whose vote does not match loses a stake of one. Nothing checks the votes against the true answer. An outside party wants the result no and has committed, in a way the voters believe, to pay three to every voter who votes no if the result is yes; if the result is no it pays nothing. A voter cares only about what it is paid. The honest strategy is to vote the answer one knows. Requirements that quantify over the number of voters, the reward, the stake, the target and the bribe hold for all of them; a bribe of zero is the oracle with no briber. Requirements whose names begin with rules, median, near, threshold, caring, contest, briber or lending are about variants of this vote that the requirement itself states: another rule for the result or for who is rewarded, voters who also value a true result, a defender's counter-bribe, the briber's own account, and a lender that takes the result as a price. They are statements about payoffs as functions of the votes and are not statements about the arena's game."⟩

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
      (environment_mem typical 5)).Nash (always 5 false)⟩,
  ⟨"rules/target-report-is-at-least-as-good-under-any-rule",
    ∀ (n : ℕ) (R : Type) [DecidableEq R] (o : Offer R) (agg : (Fin n → R) → R)
      (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ),
      (∀ (p : Fin n → R) (j : Fin n), p j = agg p → rewarded p j = true) →
      (∀ p, 0 ≤ penalty p ∧ penalty p ≤ o.stake) → o.reward + o.stake ≤ o.bribe →
      ∀ (reports : Fin n → R) (i : Fin n),
        rulePay o agg rewarded penalty reports i ≤
          rulePay o agg rewarded penalty (Function.update reports i o.target) i⟩,
  ⟨"rules/attack-is-free-under-any-rule",
    ∀ (n : ℕ) (R : Type) [DecidableEq R] (o : Offer R) (agg : (Fin n → R) → R)
      (reports : Fin n → R), agg reports = o.target → ruleCost o agg reports = 0⟩,
  ⟨"rules/agreement-pays-every-voter-the-reward",
    ∀ (n : ℕ) (R : Type) [DecidableEq R] (o : Offer R) (agg : (Fin n → R) → R)
      (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ), Robust agg →
      (∀ (p : Fin n → R) (j : Fin n), p j = agg p → rewarded p j = true) →
      ∀ (i : Fin n) (v : R), rulePay o agg rewarded penalty (fun _ => v) i = o.reward⟩,
  ⟨"rules/agreement-on-any-value-is-stable-below-the-threshold",
    ∀ (n : ℕ) (R : Type) [DecidableEq R] (o : Offer R) (agg : (Fin n → R) → R)
      (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ), Robust agg →
      DissentUnpaid rewarded → ∀ (reports : Fin n → R) (i : Fin n) (v : R),
      (∀ j, j ≠ i → reports j = v) → 0 ≤ penalty reports →
      o.bribe ≤ o.reward + penalty reports →
      rulePay o agg rewarded penalty reports i ≤ o.reward⟩,
  ⟨"rules/voter-leaves-any-agreement-for-the-target-above-the-threshold",
    ∀ (n : ℕ) (R : Type) [DecidableEq R] (o : Offer R) (agg : (Fin n → R) → R)
      (rewarded : (Fin n → R) → Fin n → Bool) (penalty : (Fin n → R) → ℝ), Robust agg →
      DissentUnpaid rewarded → ∀ (reports : Fin n → R) (i : Fin n) (v : R),
      (∀ j, j ≠ i → reports j = v) → reports i = o.target → v ≠ o.target →
      penalty reports ≤ o.stake → o.reward + o.stake < o.bribe →
      o.reward < rulePay o agg rewarded penalty reports i⟩,
  ⟨"rules/certified-oracle-is-majority-with-exact-reward-and-constant-stake",
    ∀ (n : ℕ) (s : Setting) (votes : Fin n → Bool) (i : Fin n),
      rulePay s.offer majority (exactReward majority) (fun _ => s.stake) votes i =
        voterPay s votes i⟩,
  ⟨"rules/one-voter-cannot-move-a-majority-of-three-or-more",
    ∀ (n : ℕ), 3 ≤ n → Robust (majority : (Fin n → Bool) → Bool)⟩,
  ⟨"median/one-voter-in-three-cannot-move-the-median", Robust medianRule⟩,
  ⟨"median/target-report-is-at-least-as-good",
    ∀ (o : Offer ℤ), o.reward + o.stake ≤ o.bribe → ∀ (reports : Fin 3 → ℤ) (i : Fin 3),
      rulePay o medianRule (exactReward medianRule) (fun _ => o.stake) reports i ≤
        rulePay o medianRule (exactReward medianRule) (fun _ => o.stake)
          (Function.update reports i o.target) i⟩,
  ⟨"median/agreement-on-any-number-is-stable-below-the-threshold",
    ∀ (o : Offer ℤ), o.bribe ≤ o.reward + o.stake →
      ∀ (reports : Fin 3 → ℤ) (i : Fin 3) (v : ℤ), (∀ j, j ≠ i → reports j = v) →
      rulePay o medianRule (exactReward medianRule) (fun _ => o.stake) reports i ≤ o.reward⟩,
  ⟨"median/voter-leaves-any-agreement-for-the-target-above-the-threshold",
    ∀ (o : Offer ℤ), o.reward + o.stake < o.bribe →
      ∀ (reports : Fin 3 → ℤ) (i : Fin 3) (v : ℤ), (∀ j, j ≠ i → reports j = v) →
      reports i = o.target → v ≠ o.target →
      o.reward < rulePay o medianRule (exactReward medianRule) (fun _ => o.stake) reports i⟩,
  ⟨"near/reward-for-nearby-reports-lets-any-bribe-move-a-voter",
    ∀ (n : ℕ) (o : Offer ℤ) (agg : (Fin n → ℤ) → ℤ) (band : ℤ) (penalty : (Fin n → ℤ) → ℝ),
      Robust agg → ∀ (reports : Fin n → ℤ) (i : Fin n) (v : ℤ),
      (∀ j, j ≠ i → reports j = v) → reports i = o.target → v ≠ o.target →
      |o.target - v| ≤ band →
      rulePay o agg (nearReward agg band) penalty reports i = o.reward + o.bribe⟩,
  ⟨"threshold/briber-that-wants-yes-pays-fewer-voters-than-yes-needs",
    ∀ (n k : ℕ) (o : Offer Bool) (votes : Fin n → Bool), o.target = true →
      ruleCost o (atLeast k) votes ≤ ((k - 1 : ℕ) : ℝ) * o.bribe⟩,
  ⟨"threshold/briber-that-wants-no-pays-at-most-the-voters-yes-can-spare",
    ∀ (n k : ℕ) (o : Offer Bool) (votes : Fin n → Bool), o.target = false →
      ruleCost o (atLeast k) votes ≤ ((n - k : ℕ) : ℝ) * o.bribe⟩,
  ⟨"caring/every-count-of-the-others-is-decisive-or-decided",
    ∀ (n others : ℕ), Pivotal n others ∨ Decided n others⟩,
  ⟨"caring/vote-decides-when-half-the-others-vote-yes", ∀ (n : ℕ), Pivotal n (n / 2)⟩,
  ⟨"caring/lying-is-not-dominant-whatever-the-bribe",
    ∀ (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ), Pivotal n others →
      0 < value → s.target ≠ truth →
      carePay s value truth n others s.target < carePay s value truth n others truth⟩,
  ⟨"caring/target-is-at-least-as-good-when-the-vote-does-not-decide",
    ∀ (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ), Decided n others →
      s.reward + s.stake ≤ s.bribe → ∀ (x : Bool),
      carePay s value truth n others x ≤ carePay s value truth n others s.target⟩,
  ⟨"caring/target-gains-the-reward-and-the-stake-where-it-wins",
    ∀ (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ),
      (∀ x, result n (ballots others x) = s.target) →
      carePay s value truth n others s.target - carePay s value truth n others (!s.target) =
        s.reward + s.stake⟩,
  ⟨"caring/target-gains-the-bribe-less-reward-and-stake-where-it-loses",
    ∀ (s : Setting) (value : ℝ) (truth : Bool) (n others : ℕ),
      (∀ x, result n (ballots others x) = !s.target) →
      carePay s value truth n others s.target - carePay s value truth n others (!s.target) =
        s.bribe - s.stake - s.reward⟩,
  ⟨"caring/agreement-is-still-stable-below-the-threshold",
    ∀ (s : Setting) (value : ℝ) (truth : Bool) (n : ℕ), 3 ≤ n →
      s.bribe ≤ s.reward + s.stake → ∀ (v x : Bool),
      carePay s value truth n (if v = true then n - 1 else 0) x ≤
        carePay s value truth n (if v = true then n - 1 else 0) v⟩,
  ⟨"caring/voter-still-leaves-a-unanimous-vote-above-the-threshold",
    ∀ (s : Setting) (value : ℝ) (truth : Bool) (n : ℕ), 3 ≤ n →
      s.reward + s.stake < s.bribe →
      carePay s value truth n (if (!s.target) = true then n - 1 else 0) (!s.target) <
        carePay s value truth n (if (!s.target) = true then n - 1 else 0) s.target⟩,
  ⟨"contest/small-counter-bribe-leaves-the-target-at-least-as-good",
    ∀ (s : Setting) (counter : ℝ) (n others : ℕ) (x : Bool), s.reward + s.stake ≤ s.bribe →
      counter ≤ s.reward + s.stake →
      contestPay s counter n others x ≤ contestPay s counter n others s.target⟩,
  ⟨"contest/voter-leaves-a-unanimous-vote-against-the-target-for-the-bribe",
    ∀ (s : Setting) (counter : ℝ) (n : ℕ), 3 ≤ n → s.reward + s.stake < s.bribe →
      contestPay s counter n (if (!s.target) = true then n - 1 else 0) (!s.target) <
        contestPay s counter n (if (!s.target) = true then n - 1 else 0) s.target⟩,
  ⟨"contest/voter-leaves-a-unanimous-vote-for-the-target-for-the-counter-bribe",
    ∀ (s : Setting) (counter : ℝ) (n : ℕ), 3 ≤ n → s.reward + s.stake < counter →
      contestPay s counter n (if s.target = true then n - 1 else 0) s.target <
        contestPay s counter n (if s.target = true then n - 1 else 0) (!s.target)⟩,
  ⟨"contest/voter-whose-vote-decides-earns-the-reward-either-way",
    ∀ (s : Setting) (counter : ℝ) (n others : ℕ), Pivotal n others → ∀ (x : Bool),
      contestPay s counter n others x = s.reward⟩,
  ⟨"contest/voter-against-a-winning-target-collects-the-counter-bribe",
    ∀ (s : Setting) (counter : ℝ) (n others : ℕ),
      (∀ x, result n (ballots others x) = s.target) →
      contestPay s counter n others (!s.target) = -s.stake + counter⟩,
  ⟨"contest/briber-or-defender-pays-nothing",
    ∀ (n : ℕ) (s : Setting) (counter : ℝ) (votes : Fin n → Bool),
      cost s votes = 0 ∨ defenceCost s counter votes = 0⟩,
  ⟨"contest/losing-defender-pays-every-voter-against-the-target",
    ∀ (n : ℕ) (s : Setting) (counter : ℝ) (votes : Fin n → Bool),
      result n (yesCount votes) = s.target →
      defenceCost s counter votes =
        ((Finset.univ.filter (fun i => votes i ≠ s.target)).card : ℝ) * counter⟩,
  ⟨"briber/keeps-the-whole-gain-when-the-result-is-the-target",
    ∀ (n : ℕ) (s : Setting) (gain : ℝ) (votes : Fin n → Bool),
      result n (yesCount votes) = s.target → briberNet s gain votes = gain⟩,
  ⟨"briber/any-gain-makes-the-promise-worth-making",
    ∀ (n : ℕ) (s : Setting) (gain : ℝ), 1 ≤ n →
      briberNet s gain (fun _ : Fin n => s.target) = gain⟩,
  ⟨"briber/loses-at-most-the-bribe-for-half-the-voters",
    ∀ (n : ℕ) (s : Setting) (gain : ℝ) (votes : Fin n → Bool), 0 ≤ gain →
      -((n : ℝ) / 2 * s.bribe) ≤ briberNet s gain votes⟩,
  ⟨"lending/true-result-leaves-the-borrower-nothing-to-gain",
    ∀ (acts : List Finance.MarketMaker.Act),
      Finance.MarketMaker.worth 1 ((votedVenue true).run acts Finance.MarketMaker.bank) 0 ≤
        Finance.MarketMaker.worth 1 Finance.MarketMaker.bank 0⟩,
  ⟨"lending/false-result-overvalues-the-collateral", ¬ (votedVenue false).Conservative 1⟩,
  ⟨"lending/false-result-pays-the-borrower-six-hundred",
    Finance.MarketMaker.worth 1
        ((votedVenue false).run [Finance.MarketMaker.Act.borrow 1000]
          Finance.MarketMaker.bank) 0 -
      Finance.MarketMaker.worth 1 Finance.MarketMaker.bank 0 = 600⟩,
  ⟨"lending/lender-pays-the-six-hundred",
    Finance.MarketMaker.worth 1
        ((votedVenue false).run [Finance.MarketMaker.Act.borrow 1000]
          Finance.MarketMaker.bank) 1 -
      Finance.MarketMaker.worth 1 Finance.MarketMaker.bank 1 = -600⟩,
  ⟨"instance/certified-oracle-briber-keeps-the-lending-gain",
    briberNet typical 600 (fun _ : Fin 5 => false) = 600⟩]

abbrev bundle : Verification.Bundle 5 := ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

/-- Every named requirement of the Schelling oracle bundle holds for its model. -/
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact fun n R inst o agg rewarded penalty covers bounded large reports i =>
      @rule_target_dominant n R inst o agg rewarded penalty covers bounded large reports i
  · exact fun n R inst o agg reports success => @rule_cost_zero n R inst o agg reports success
  · exact fun n R inst o agg rewarded penalty robust covers i v =>
      @rule_unanimous n R inst o agg rewarded penalty robust covers i v
  · exact fun n R inst o agg rewarded penalty robust unpaid reports i v others nonneg small =>
      @rule_agreement_stable n R inst o agg rewarded penalty robust unpaid reports i v others
        nonneg small
  · exact fun n R inst o agg rewarded penalty robust unpaid reports i v others own off
        bounded strict =>
      @rule_agreement_breaks n R inst o agg rewarded penalty robust unpaid reports i v others
        own off bounded strict
  · exact fun _ s votes i => rule_majority s votes i
  · exact fun _ three => majority_robust three
  · exact median_robust
  · exact fun o large reports i =>
      rule_target_dominant o medianRule (exactReward medianRule) (fun _ => o.stake)
        (exact_covers medianRule) (fun _ => ⟨o.stake_nonneg, le_refl o.stake⟩) large reports i
  · exact fun o small reports i v others =>
      rule_agreement_stable o medianRule (exactReward medianRule) (fun _ => o.stake)
        median_robust (exact_unpaid medianRule median_robust) reports i v others
        o.stake_nonneg small
  · exact fun o strict reports i v others own off =>
      rule_agreement_breaks o medianRule (exactReward medianRule) (fun _ => o.stake)
        median_robust (exact_unpaid medianRule median_robust) reports i v others own off
        (le_refl o.stake) strict
  · exact fun _ o agg band penalty robust reports i v others own off close =>
      near_dissent_paid o agg band penalty robust reports i v others own off close
  · exact fun _ k o votes wantsYes => threshold_budget_yes o k votes wantsYes
  · exact fun _ k o votes wantsNo => threshold_budget_no o k votes wantsNo
  · exact fun n others => pivotal_or_decided n others
  · exact fun n => pivotal_half n
  · exact fun s value truth n others pivotal positive lie =>
      care_truth_better s value truth n others pivotal positive lie
  · exact fun s value truth n others decided large x =>
      care_target_decided s value truth n others decided large x
  · exact fun s value truth n others wins => care_gap_winning s value truth n others wins
  · exact fun s value truth n others loses => care_gap_losing s value truth n others loses
  · exact fun s value truth n three small v x =>
      care_agreement_stable s value truth n three small v x
  · exact fun s value truth n three strict => care_switch_gain s value truth n three strict
  · exact fun s counter n others x large small =>
      contest_target_dominant s counter n others x large small
  · exact fun s counter n three strict => contest_attack_breaks s counter n three strict
  · exact fun s counter n three strict => contest_defence_breaks s counter n three strict
  · exact fun s counter n others pivotal x => contest_pivotal s counter n others pivotal x
  · exact fun s counter n others wins => contest_winning_against s counter n others wins
  · exact fun _ s counter votes => one_side_pays s counter votes
  · exact fun _ s counter votes lost => defence_cost_lost s counter votes lost
  · exact fun _ s gain votes success => briber_success s gain votes success
  · exact fun _ s gain pos => briber_all_target s gain pos
  · exact fun _ s gain votes nonneg => briber_floor s gain votes nonneg
  · exact fun acts => true_result_resists acts
  · exact false_result_overvalues
  · exact false_result_pays
  · exact false_result_cost
  · exact briber_all_target typical 600 (show 1 ≤ 5 by norm_num)

end Dovetail.Examples.SchellingOracle
