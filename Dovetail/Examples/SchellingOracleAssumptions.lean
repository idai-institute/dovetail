import Dovetail.Examples.SchellingOracle
import Dovetail.Protocol.Assumptions

/-! Typed premises for a deployment of the Schelling-point oracle.

The certificate is about a model: a voter whose vote does not match loses the
stake, the briber's promise is believed and kept, and every voter knows the
answer. Here those are premises about a deployment, each stated as a property
of what is installed or of what the voters know, and each deployment-level
conclusion names the premises it uses.

A deployment consists of what is installed, the true answer, and what each of
five voters believes the answer to be. What is installed is the reward, the
stake posted, what a voter whose vote does not match in fact loses, the
briber's target, what it has promised and what it in fact pays. The payoffs
are those of the oracle with the amount in fact lost in place of the stake and
the amount in fact paid in place of the bribe.

* With the stake collected as posted, a payment of at most the reward plus the
  posted stake buys nothing: no voter earns more than the reward in any vote.
  Nothing about the promise or about what the voters know is needed.
* With the promise kept, a promise of at least the reward plus what is in fact
  lost makes a vote for the target at least as good as any other, whatever the
  others do. Nothing about the posted stake or about what the voters know is
  needed.
* With every voter knowing the answer, honest votes give the true answer and
  earn each voter the reward. Nothing about the stake or the promise is needed.

Three deployments show that the premises are not redundant: with a stake that
is not collected, a payment within the reward and the posted stake is worth
more than the reward to a voter who switches alone; with a promise that is not
kept, a voter who switches alone does worse than one who votes with the rest;
with three of five voters mistaken, honest votes give the wrong answer.

The premises are obligations on a deployment. Whether voters believe a
promise, and which equilibrium they settle on, are not modelled. -/
namespace Dovetail.Examples.SchellingOracle
open Verification
open Mechanisms.SchellingOracle
open scoped BigOperators
set_option maxRecDepth 16384

/-- What is installed. -/
structure Installation where
  /-- The reward for a vote that matches the result. -/
  reward : ℕ
  /-- The stake posted. -/
  stake : ℕ
  /-- What a voter whose vote does not match in fact loses. -/
  slashed : ℕ
  /-- The result the briber wants. -/
  target : Bool
  /-- What the briber has promised each voter for the target. -/
  promised : ℕ
  /-- What the briber in fact pays such a voter when the result is not the target. -/
  paid : ℕ

/-- The certified oracle: a reward of one, a stake of one that is collected, and
a briber that wants the answer no, has promised three and pays it. -/
def specified : Installation := ⟨1, 1, 1, false, 3, 3⟩

/-- A stake of three that is collected, against the same promise. -/
def guarded : Installation := ⟨1, 3, 3, false, 3, 3⟩

/-- A stake of three is posted and nothing is collected. -/
def unslashed : Installation := ⟨1, 3, 0, false, 3, 3⟩

/-- The briber has promised three and pays nothing. -/
def unpaid : Installation := ⟨1, 1, 1, false, 3, 0⟩

/-- Voter zero votes for the target and the other four against it. -/
def loneAgainst (target : Bool) : Fin 5 → Bool := fun j => if j = 0 then target else !target

/-- Every voter believes the answer is yes. -/
def informed : Fin 5 → Bool := fun _ => true

/-- Two voters believe the answer is yes and three that it is no. -/
def mistaken : Fin 5 → Bool := ![true, true, false, false, false]

/-- Among five voters who vote alike the result is their vote. -/
theorem agreed_result : ∀ v : Bool, result 5 (yesCount (fun _ : Fin 5 => v)) = v := by
  decide +kernel

/-- With two of five voters believing yes and three believing no, the count of their beliefs
gives the result no. -/
theorem mistaken_result : result 5 (yesCount mistaken) = false := by
  decide +kernel

noncomputable section

namespace Installation

/-- The setting in force: what is in fact lost and what is in fact paid. -/
def enforced (s : Installation) : Setting :=
  ⟨(s.reward : ℝ), (s.slashed : ℝ), s.target, (s.paid : ℝ), Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- With the stake collected as posted, a payment of at most the reward plus
the posted stake leaves no voter with more than the reward in any vote. -/
theorem within_buys_nothing (s : Installation) (collected : s.slashed = s.stake)
    (small : s.paid ≤ s.reward + s.stake) {n : ℕ} (votes : Fin n → Bool) (i : Fin n) :
    voterPay s.enforced votes i ≤ (s.reward : ℝ) := by
  have bound : s.enforced.bribe ≤ s.enforced.reward + s.enforced.stake := by
    show (s.paid : ℝ) ≤ (s.reward : ℝ) + (s.slashed : ℝ)
    rw [collected]
    exact_mod_cast small
  exact voter_le_reward s.enforced votes i bound

/-- With the promise kept, a promise of at least the reward plus what is in
fact lost makes a vote for the target at least as good as any vote that
differs only in the voter's own vote. -/
theorem kept_makes_dominant (s : Installation) (kept : s.paid = s.promised)
    (large : s.reward + s.slashed ≤ s.promised) {n : ℕ} (votes votes' : Fin n → Bool)
    (i : Fin n) (same : ∀ j, j ≠ i → votes j = votes' j) (own : votes' i = s.target) :
    voterPay s.enforced votes i ≤ voterPay s.enforced votes' i := by
  have bound : s.enforced.reward + s.enforced.stake ≤ s.enforced.bribe := by
    show (s.reward : ℝ) + (s.slashed : ℝ) ≤ (s.paid : ℝ)
    rw [kept]
    exact_mod_cast large
  exact target_vote_dominant s.enforced votes votes' i same own bound

end Installation

/-- A voter who votes for the target while the other four vote against it
loses the stake and earns the bribe. -/
theorem lone_pay (s : Setting) :
    voterPay s (loneAgainst s.target) 0 = -s.stake + s.bribe := by
  have three : 3 ≤ 5 := by decide
  have own : loneAgainst s.target 0 = s.target := by
    show (if (0 : Fin 5) = 0 then s.target else !s.target) = s.target
    rw [if_pos rfl]
  have rest : ∀ j : Fin 5, j ≠ 0 → loneAgainst s.target j = !s.target := by
    intro j apart
    show (if j = 0 then s.target else !s.target) = !s.target
    rw [if_neg apart]
  exact switch_voter s three (loneAgainst s.target) 0 own rest

/-- A deployment: what is installed, the true answer, and what each of five
voters believes the answer to be. -/
structure Platform where
  installed : Installation
  truth : Bool
  known : Fin 5 → Bool

/-- The certified oracle with every voter knowing that the answer is yes. -/
def ideal : Platform := ⟨specified, true, informed⟩

/-- With every voter knowing the answer, honest votes give the true answer and
earn each voter the reward. -/
theorem Platform.honest_votes (p : Platform) (agree : ∀ i, p.known i = p.truth) :
    result 5 (yesCount p.known) = p.truth ∧
      ∀ i, voterPay p.installed.enforced p.known i = (p.installed.reward : ℝ) := by
  have same : p.known = fun _ => p.truth := funext agree
  have one : 1 ≤ 5 := by decide
  rw [same]
  exact ⟨agreed_result p.truth,
    fun i => unanimous_voter p.installed.enforced one p.truth i⟩

/-- With a stake that is posted and not collected, a payment within the reward
plus the posted stake is worth more than the reward to a voter who switches to
the target alone. -/
theorem unslashed_pays :
    unslashed.paid ≤ unslashed.reward + unslashed.stake ∧
      (unslashed.reward : ℝ) <
        voterPay unslashed.enforced (loneAgainst unslashed.target) 0 := by
  refine ⟨by decide, ?_⟩
  have lone : voterPay unslashed.enforced (loneAgainst unslashed.target) 0 =
      -unslashed.enforced.stake + unslashed.enforced.bribe := lone_pay unslashed.enforced
  rw [lone]
  show ((1 : ℕ) : ℝ) < -((0 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)
  norm_num

/-- With a promise that covers the reward and the stake and is not kept, a
voter who switches to the target alone does worse than one who votes against
it with the rest. -/
theorem unpaid_loses :
    unpaid.reward + unpaid.slashed ≤ unpaid.promised ∧
      voterPay unpaid.enforced (loneAgainst unpaid.target) 0 <
        voterPay unpaid.enforced (fun _ : Fin 5 => !unpaid.target) 0 := by
  refine ⟨by decide, ?_⟩
  have one : 1 ≤ 5 := by decide
  have lone : voterPay unpaid.enforced (loneAgainst unpaid.target) 0 =
      -unpaid.enforced.stake + unpaid.enforced.bribe := lone_pay unpaid.enforced
  have together : voterPay unpaid.enforced (fun _ : Fin 5 => !unpaid.target) 0 =
      unpaid.enforced.reward := unanimous_voter unpaid.enforced one (!unpaid.target) 0
  rw [lone, together]
  show -((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) < ((1 : ℕ) : ℝ)
  norm_num

def premises : List (Premise Platform) := [
  ⟨"stake/collected-as-posted",
    "A voter whose vote does not match the result loses exactly the stake posted. That the stake is collected is an obligation on the contract.",
    fun p => p.installed.slashed = p.installed.stake⟩,
  ⟨"bribe/paid-as-promised",
    "The briber pays a voter for the target exactly what it promised when the result is not the target. Whether the voters believe the promise is not modelled.",
    fun p => p.installed.paid = p.installed.promised⟩,
  ⟨"voters/know-the-answer",
    "Every voter believes the answer to be the true answer. Voters with noisy or differing information are not modelled beyond this.",
    fun p => ∀ i, p.known i = p.truth⟩]

def resistArgument : Argument Platform premises where
  name := "deployment/a-payment-within-the-reward-and-the-posted-stake-buys-nothing"
  description := "If what the briber pays is at most the reward plus the stake posted, then for every number of voters and every vote no voter earns more than the reward, which is what agreeing with the others earns. Nothing about the promise or about what the voters know is needed."
  dependencies := ["stake/collected-as-posted"]
  known := by simp [premises]
  conclusion p := p.installed.paid ≤ p.installed.reward + p.installed.stake →
    ∀ (n : ℕ) (votes : Fin n → Bool) (i : Fin n),
      voterPay p.installed.enforced votes i ≤ (p.installed.reward : ℝ)
  proof p evidence := by
    have collected : p.installed.slashed = p.installed.stake :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    intro small n votes i
    exact p.installed.within_buys_nothing collected small votes i

def takeoverArgument : Argument Platform premises where
  name := "deployment/a-kept-promise-of-the-reward-and-the-stake-makes-the-target-dominant"
  description := "If the promise is at least the reward plus what a voter in fact loses, then for every number of voters a vote for the target is at least as good for a voter as any other vote, whatever the others do. Nothing about the posted stake or about what the voters know is needed."
  dependencies := ["bribe/paid-as-promised"]
  known := by simp [premises]
  conclusion p := p.installed.reward + p.installed.slashed ≤ p.installed.promised →
    ∀ (n : ℕ) (votes votes' : Fin n → Bool) (i : Fin n),
      (∀ j, j ≠ i → votes j = votes' j) → votes' i = p.installed.target →
      voterPay p.installed.enforced votes i ≤ voterPay p.installed.enforced votes' i
  proof p evidence := by
    have kept : p.installed.paid = p.installed.promised :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    intro large n votes votes' i same own
    exact p.installed.kept_makes_dominant kept large votes votes' i same own

def honestArgument : Argument Platform premises where
  name := "deployment/honest-votes-give-the-true-answer-and-earn-the-reward"
  description := "When each of the five voters votes what it believes, the result is the true answer and each voter earns the reward. Nothing about the stake or the promise is needed."
  dependencies := ["voters/know-the-answer"]
  known := by simp [premises]
  conclusion p := result 5 (yesCount p.known) = p.truth ∧
    ∀ i, voterPay p.installed.enforced p.known i = (p.installed.reward : ℝ)
  proof p evidence := by
    have agree : ∀ i, p.known i = p.truth :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    exact p.honest_votes agree

abbrev assurance : Assurance bundle where
  Subject := Platform
  premises := premises
  established := [
    ⟨"boundary/a-stake-that-is-not-collected-lets-a-smaller-payment-buy-a-vote",
      "On an installation with a reward of one and a posted stake of three of which nothing is collected, a payment of three is within the reward plus the posted stake, and a voter who switches to the target alone earns more than the reward. The premise on the stake is not redundant.",
      unslashed.paid ≤ unslashed.reward + unslashed.stake ∧
        (unslashed.reward : ℝ) <
          voterPay unslashed.enforced (loneAgainst unslashed.target) 0,
      unslashed_pays⟩,
    ⟨"boundary/a-promise-that-is-not-kept-leaves-the-target-vote-a-loss",
      "On an installation where the promise covers the reward and the stake and nothing is paid, a voter who switches to the target alone does strictly worse than a voter who votes against it with the rest. The premise on the promise is not redundant.",
      unpaid.reward + unpaid.slashed ≤ unpaid.promised ∧
        voterPay unpaid.enforced (loneAgainst unpaid.target) 0 <
          voterPay unpaid.enforced (fun _ : Fin 5 => !unpaid.target) 0,
      unpaid_loses⟩,
    ⟨"boundary/mistaken-voters-voting-honestly-give-the-wrong-answer",
      "With two voters believing yes and three believing no, honest votes give the result no. If the answer is yes the result is wrong although nobody lied. The premise on what the voters know is not redundant.",
      result 5 (yesCount mistaken) = false, mistaken_result⟩]
  arguments := [resistArgument, takeoverArgument, honestArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨ideal, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rfl
    · rfl
    · exact fun _ => rfl
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def stakePackage : AssumptionPackage premises :=
  ⟨"collected-stake", "A voter whose vote does not match loses the stake posted.",
    ["stake/collected-as-posted"], by decide, by simp [premises]⟩

def promisePackage : AssumptionPackage premises :=
  ⟨"kept-promise", "The briber pays what it promised.",
    ["bribe/paid-as-promised"], by decide, by simp [premises]⟩

def knowledgePackage : AssumptionPackage premises :=
  ⟨"informed-voters", "Every voter knows the true answer.",
    ["voters/know-the-answer"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [stakePackage, promisePackage, knowledgePackage], by decide⟩

end
end Dovetail.Examples.SchellingOracle
