import Dovetail.Examples.CommitReveal
import Dovetail.Consensus.CommitRevealService
import Dovetail.Consensus.CommitRevealRestart
import Dovetail.Consensus.CommitRevealRerun
import Dovetail.Examples.LeaderElection
import Dovetail.Protocol.Verification
import Mathlib.Data.ZMod.Basic

/-! Certificate for the commit-and-reveal beacon and its last revealer.

The certified model has three possible outputs, two other participants with
fixed committed values, a prize of two for one output and a deposit of one, so
the deposit does not cover the stake. The requirements quantify over every
finite commutative group, every number of participants and every setting.

About the beacon: the output is uniform as soon as one honest value is; one
withholding option at most doubles any probability and exactly doubles the
chance of a single target; always revealing is a Nash profile, randomised
strategies included, when the deposit covers the largest payoff difference, and
is not one when a prize exceeds the deposit.

About its consumers: every event on a consumer's outcome is at most twice as
likely as with a uniform source, and any non-negative total is at most doubled,
with no reliance on the deposit; a consumer whose stake the deposit covers sees
a uniform source in equilibrium. In an election where the output names the
leader, the bias of a withholding last revealer is taken from exactly one other
participant. The existing four-coin election keeps its law when its coins are
decoded from the output. As a service, the beacon under revealing gives every
client program the law it would have against an ideal uniform source.

Commitments are assumed hiding and binding, the deposit enforceable and the
last position fixed. Incentives are analysed for one round and one participant
in the last position, and a withheld value is left out of the output.

The last group of requirements changes one of those things at a time. If a
withheld value is replaced by a default, the default can be forced at every sum
and nothing is gained elsewhere; the deposit needed is the same. If two
participants reveal last and act together, the bound is four times and their
stakes add. If a withheld value restarts the round, the bias grows with the
number of restarts and tends to certainty, and the deposit needed is only the
prize divided by the size of the group. The restart rule is analysed as a
decision problem for the last revealer, not in the arena.

The requirements named `rerun/` compare the main model's rule, which leaves a
withheld value out, with a variant in which a withholder is dropped and the
round run again, so that a coalition of `c` participants causes at most `c`
reruns. Any deposit that deters withholding in the main model deters it under
rerun, and for a prize the deposit needed is smaller by the size of the group.
With one rerun no rule gives a set of outputs more than the main model's rule
gives it for some withheld value, and a single target gets strictly less. The
comparison is over the withheld value: a set that subtracting the withheld
value carries to itself cannot be favoured in the main model and is favoured by
a rerun. The rerun rule is analysed as a decision problem, not in the arena.
When nothing is withheld the output is uniform and no round is rerun, so a
deposit that deters leaves the extra rounds to participants that fail to reveal
for other reasons; what such a round costs is not modelled. Against the rule
that replaces a withheld value by a default, which lets the last revealer
obtain the default at every sum, one rerun reaches no output as often. -/
noncomputable section
namespace Dovetail.Examples.CommitReveal
open Consensus.CommitReveal
open scoped BigOperators

/-- The certified instance: values modulo three, two other participants, a
prize of two for the output zero and a deposit of one. -/
def typical : Setting (ZMod 3) := ⟨2, ![1, 2], prize 2 0, 1⟩

/-- Two late revealers with the values one and two modulo five reach the target
zero at four of the five sums. -/
theorem pair_quadruples : (hitsPair (1 : ZMod 5) 2 (greedyPair 0 1 2) {0}).card = 4 := by
  decide +kernel

/-- Modulo five and with no deposit, one restart reaches the target less often
than the doubling does, and two restarts more often. -/
theorem restart_instance :
    (restarted (retry (0 : ZMod 5)) 1 0).toReal < 2 / 5 ∧
      2 / 5 < (restarted (retry (0 : ZMod 5)) 2 0).toReal := by
  have size : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  have one := restarted_miss (0 : ZMod 5) 1
  have two := restarted_miss (0 : ZMod 5) 2
  rw [size] at one two
  have first : ((1 : ℝ) - 5⁻¹) ^ (1 + 1) = 16 / 25 := by norm_num
  have second : ((1 : ℝ) - 5⁻¹) ^ (2 + 1) = 64 / 125 := by norm_num
  rw [first] at one
  rw [second] at two
  constructor <;> linarith

/-- For some withheld value, leaving it out gives a set of outputs at least the
probability that any rule gives it with one rerun. -/
theorem exclusion_matches_rerun {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (W : Finset G) :
    ∃ x : G, ∀ rule : ℕ → G → Bool, rerunValue (landsIn W) 0 rule 1 ≤
      (Fintype.card G : ℝ)⁻¹ * ((hits x (greedyOn W) W).card : ℝ) := by
  obtain ⟨x, enough⟩ := exclusion_some_value W
  refine ⟨x, fun rule => ?_⟩
  have bound := rerun_event_le W rule 1
  have same : (1 - density W) ^ (1 + 1) = (1 - density W) ^ 2 := by norm_num
  rw [same] at bound
  exact le_trans bound enough

/-- Modulo five and with no deposit, two reruns reach the target less often
than two late revealers who act together do when their values are left out. -/
theorem rerun_pair_instance (rule : ℕ → ZMod 5 → Bool) :
    rerunValue (prize 1 (0 : ZMod 5)) 0 rule 2 <
      (5 : ℝ)⁻¹ * ((hitsPair (1 : ZMod 5) 2 (greedyPair 0 1 2) {0}).card : ℝ) := by
  have size : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  have three : (((2 : ℕ) : ℝ) + 1) * (5 : ℝ)⁻¹ = 3 / 5 := by norm_num
  have four : (5 : ℝ)⁻¹ * ((4 : ℕ) : ℝ) = 4 / 5 := by norm_num
  have bound := rerun_target_le_linear (0 : ZMod 5) rule 2
  rw [size, three] at bound
  rw [pair_quadruples, four]
  linarith [bound]

/-- Modulo four, the set of the outputs zero and two and the withheld value
two: leaving the value out reaches the set at no more than two of the four
sums whatever the rule, and one rerun gives it three quarters. -/
theorem invariant_instance :
    (∀ rule : ZMod 4 → Bool, (hits (2 : ZMod 4) rule {0, 2}).card ≤ 2) ∧
      rerunValue (landsIn ({0, 2} : Finset (ZMod 4))) 0
        (retryRule ({0, 2} : Finset (ZMod 4))) 1 = 3 / 4 := by
  have size : (Fintype.card (ZMod 4) : ℝ) = 4 := by simp [ZMod.card]
  have count : ({0, 2} : Finset (ZMod 4)).card = 2 := by decide +kernel
  have invariant : ({0, 2} : Finset (ZMod 4)).image (fun w => w - 2) = {0, 2} := by
    decide +kernel
  have dense : density ({0, 2} : Finset (ZMod 4)) = 1 / 2 := by
    show (Fintype.card (ZMod 4) : ℝ)⁻¹ * ((({0, 2} : Finset (ZMod 4)).card : ℕ) : ℝ) = 1 / 2
    rw [size, count]
    norm_num
  have miss := retryRule_miss ({0, 2} : Finset (ZMod 4)) 1
  rw [dense] at miss
  have square : ((1 : ℝ) - 1 / 2) ^ (1 + 1) = 1 / 4 := by norm_num
  rw [square] at miss
  refine ⟨fun rule => ?_, by linarith [miss]⟩
  have bound := hits_invariant_card_le (2 : ZMod 4) rule {0, 2} invariant
  rw [count] at bound
  exact bound

/-- On the certified instance, where the deposit of one is below the prize of two, always
revealing is not a Nash profile of the arena's game when the last revealer's value is nonzero. -/
theorem typical_not_nash (θ : (arena typical).Types) (nonzero : θ 0 ≠ 0) :
    ¬ ((context typical).game θ (environment typical) (environment_mem typical)).Nash
      (policy typical (fun _ _ => false)) := by
  refine honest_not_nash typical θ (t := 0) (V := 2) rfl nonzero ?_
  show (1 : ℝ) < 2
  norm_num

abbrev model : Verification.Model 1 := ⟨arena typical, context typical,
  policy typical (fun _ _ => false),
  "One round of a commit-and-reveal beacon. Every participant commits to a value in a finite commutative group and then reveals it; the output is the sum of the revealed values, and a withheld value is left out. Commitments are hiding and binding. The other participants' committed values are arbitrary and fixed, one further honest value is uniform and independent, and the last revealer sees the sum of all of them before deciding whether to reveal. Withholding forfeits a deposit. The last revealer's utility is the value a consumer attaches to the output, less the deposit if it withheld. The certified instance has values modulo three, a prize of two for one output and a deposit of one. Requirements that quantify over groups and settings hold for every finite commutative group and every number of participants."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"semantics/execution-is-a-function-of-the-honest-value",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G)
      (rule : G → G → Bool) (θ : (arena s).Types),
      (arena s).run θ (policy s rule) (environment s) 1 =
        (PMF.uniformOfFintype G).map
          (fun a => after s rule θ (History.start (opening (θ 0) a)))⟩,
  ⟨"semantics/payoff-is-the-average-over-the-sums-seen",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G)
      (rule : G → G → Bool) (θ : (arena s).Types),
      ((context s).game θ (environment s) (environment_mem s)).payoff (policy s rule) 0 =
        (Fintype.card G : ℝ)⁻¹ * ∑ h, payoff s.value s.deposit (θ 0) (rule (θ 0)) h⟩,
  ⟨"uniformity/one-uniform-honest-value-suffices",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (c : G),
      (PMF.uniformOfFintype G).map (fun a => a + c) = PMF.uniformOfFintype G⟩,
  ⟨"bias/one-withholding-option-at-most-doubles-any-event",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x : G) (rule : G → Bool)
      (W : Finset G), (hits x rule W).card ≤ 2 * W.card⟩,
  ⟨"bias/always-revealing-is-fair",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x : G) (W : Finset G),
      (hits x (fun _ => false) W).card = W.card⟩,
  ⟨"bias/doubling-is-attained-for-a-single-target",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x t : G), x ≠ 0 →
      (hits x (greedy t) {t}).card = 2⟩,
  ⟨"bias/target-probability-doubles-in-the-arena",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G)
      (θ : (arena s).Types) (t : G), s.value = prize 1 t → s.deposit = 0 → θ 0 ≠ 0 →
      ((context s).game θ (environment s) (environment_mem s)).payoff
          (policy s (fun _ _ => false)) 0 = (Fintype.card G : ℝ)⁻¹ ∧
        ((context s).game θ (environment s) (environment_mem s)).payoff
          (policy s (fun _ => greedy t)) 0 = 2 * (Fintype.card G : ℝ)⁻¹⟩,
  ⟨"incentive/revealing-dominates-when-the-deposit-covers-the-stake",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (u : G → ℝ) (D : ℝ),
      (∀ g g', u g - u g' ≤ D) → ∀ (x : G) (rule : G → Bool) (h : G),
        payoff u D x rule h ≤ payoff u D x (fun _ => false) h⟩,
  ⟨"incentive/no-deterministic-rule-beats-revealing",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G),
      (∀ g g', s.value g - s.value g' ≤ s.deposit) → ∀ (rule : G → G → Bool)
        (θ : (arena s).Types),
        ((context s).game θ (environment s) (environment_mem s)).payoff (policy s rule) 0 ≤
          ((context s).game θ (environment s) (environment_mem s)).payoff
            (policy s (fun _ _ => false)) 0⟩,
  ⟨"incentive/revealing-not-nash-when-a-prize-exceeds-the-deposit",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G)
      (θ : (arena s).Types) (t : G) (V : ℝ), s.value = prize V t → θ 0 ≠ 0 →
      s.deposit < V →
      ¬ ((context s).game θ (environment s) (environment_mem s)).Nash
        (policy s (fun _ _ => false))⟩,
  ⟨"instance/certified-setting-has-a-profitable-withholding",
    ∀ θ : (arena typical).Types, θ 0 ≠ 0 →
      ¬ ((context typical).game θ (environment typical) (environment_mem typical)).Nash
        (policy typical (fun _ _ => false))⟩,
  ⟨"bias/target-probability-is-exactly-doubled",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x t : G), x ≠ 0 →
      outputLaw x (greedy t) t = 2 / Fintype.card G⟩,
  ⟨"consumer/every-event-on-the-outcome-at-most-doubles",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (Outcome : Type)
      (use : G → Outcome) (x : G) (rule : G → Bool) (E : Set Outcome),
      ((outputLaw x rule).map use).toOuterMeasure E ≤
        2 * ((PMF.uniformOfFintype G).map use).toOuterMeasure E⟩,
  ⟨"consumer/non-negative-total-at-most-doubles",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → ℝ),
      (∀ g, 0 ≤ f g) → ∀ (x : G) (rule : G → Bool),
        ∑ h, f (output h x (rule h)) ≤ 2 * ∑ g, f g⟩,
  ⟨"consumer/arena-output-follows-the-output-law",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G)
      (rule : G → G → Bool) (θ : (arena s).Types),
      ((arena s).run θ (policy s rule) (environment s) 1).map
          (fun h => outputOf (History.current h)) =
        (outputLaw (θ 0) (rule (θ 0))).map some⟩,
  ⟨"incentive/revealing-is-nash-when-the-deposit-covers-the-stake",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G),
      (∀ g g', s.value g - s.value g' ≤ s.deposit) → ∀ θ : (arena s).Types,
        ((context s).game θ (environment s) (environment_mem s)).Nash
          (policy s (fun _ _ => false))⟩,
  ⟨"consumer/covered-stake-gives-a-uniform-source-in-equilibrium",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (Outcome : Type)
      (s : Setting G) (θ : (arena s).Types) (k : Consumer G Outcome),
      s.value = k.value → k.Covered s.deposit →
      ((context s).game θ (environment s) (environment_mem s)).Nash
          (policy s (fun _ _ => false)) ∧
        ((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
            (fun h => (outputOf (History.current h)).map k.use) =
          (PMF.uniformOfFintype G).map (fun g => some (k.use g))⟩,
  ⟨"election/fair-in-equilibrium-when-the-deposit-covers-the-prize",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (s : Setting G)
      (θ : (arena s).Types) (m : G) (V : ℝ), s.value = prize V m → 0 ≤ V →
      V ≤ s.deposit →
      ((context s).game θ (environment s) (environment_mem s)).Nash
          (policy s (fun _ _ => false)) ∧
        ((arena s).run θ (policy s (fun _ _ => false)) (environment s) 1).map
            (fun h => outputOf (History.current h)) =
          (PMF.uniformOfFintype G).map some⟩,
  ⟨"election/bias-is-taken-from-one-participant",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x m : G), x ≠ 0 →
      (hits x (greedy m) {m}).card = 2 ∧ (hits x (greedy m) {m + x}).card = 0 ∧
        ∀ p, p ≠ m → p ≠ m + x → (hits x (greedy m) {p}).card = 1⟩,
  ⟨"election/existing-four-coin-election-keeps-its-law",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (decode : G ≃ LeaderElection.Coins) (c : G),
      Sampling.law (fun a : G => LeaderElection.elect (decode (a + c))) =
        Sampling.law LeaderElection.elect⟩,
  ⟨"component/revealing-beacon-is-an-ideal-source-for-every-client",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (Result : Type)
      (value : ℕ → G) (p : Protocol.Program (source G) Result),
      (p.run (beacon value (fun _ _ => false))).map (fun out => out.2) =
        (p.run (ideal G)).map (fun out => out.2)⟩,
  ⟨"component/each-reply-at-most-twice-as-likely-under-any-rule",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (value : ℕ → G)
      (rule : ℕ → G → Bool) (round : ℕ) (B : Set G),
      (((beacon value rule).invoke () round).map (fun out => out.2)).toOuterMeasure B ≤
        2 * (PMF.uniformOfFintype G).toOuterMeasure B⟩,
  ⟨"boundary/default-rule-forces-the-default-at-every-sum",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (d x : G),
      (hitsDefault d x (fun _ => true) {d}).card = Fintype.card G⟩,
  ⟨"boundary/default-rule-gains-nothing-away-from-the-default",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (d x : G) (rule : G → Bool)
      (W : Finset G), d ∉ W → (hitsDefault d x rule W).card ≤ W.card⟩,
  ⟨"boundary/default-rule-needs-the-same-deposit",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (u : G → ℝ) (D : ℝ),
      (∀ g g', u g - u g' ≤ D) → ∀ (d x : G) (rule : G → Bool) (h : G),
        payoffDefault u D d x rule h ≤ payoffDefault u D d x (fun _ => false) h⟩,
  ⟨"boundary/default-rule-withholding-pays-below-the-prize",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (V D : ℝ) (d x h : G),
      h + x ≠ d → D < V →
        payoffDefault (prize V d) D d x (fun _ => false) h <
          payoffDefault (prize V d) D d x (fun _ => true) h⟩,
  ⟨"boundary/two-late-revealers-at-most-quadruple-any-event",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x y : G)
      (rule : G → Bool × Bool) (W : Finset G), (hitsPair x y rule W).card ≤ 4 * W.card⟩,
  ⟨"boundary/quadrupling-is-attained-modulo-five",
    (hitsPair (1 : ZMod 5) 2 (greedyPair 0 1 2) {0}).card = 4⟩,
  ⟨"boundary/pair-reveals-when-the-deposit-covers-the-joint-stake",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (u : G → ℝ) (D : ℝ),
      (∀ g g', u g - u g' ≤ D) → ∀ (x y : G) (rule : G → Bool × Bool) (h : G),
        payoffPair u D x y rule h ≤ payoffPair u D x y (fun _ => (false, false)) h⟩,
  ⟨"boundary/stakes-of-late-revealers-add",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (V D : ℝ) (x y t : G),
      y ≠ 0 → D < V →
        ∑ h, payoffPair (prize V t) D x y (fun _ => (false, false)) h <
          ∑ h, payoffPair (prize V t) D x y (fun g => (false, greedy t (g + x))) h⟩,
  ⟨"boundary/a-deposit-that-deters-each-alone-does-not-deter-the-pair",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x y t : G), y ≠ 0 →
      (∀ g g' : G, prize 1 t g - prize 1 t g' ≤ 3 / 2) ∧
        ∑ h, payoffPair (prize 2 t) (3 / 2) x y (fun _ => (false, false)) h <
          ∑ h, payoffPair (prize 2 t) (3 / 2) x y (fun g => (false, greedy t (g + x))) h⟩,
  ⟨"boundary/restart-is-deterred-when-the-deposit-covers-the-average-gain",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (u : G → ℝ) (D : ℝ),
      (∀ g, average u - u g ≤ D) → ∀ (again : G → Bool) (k : ℕ),
        restartValue u D again k ≤ restartValue u D (fun _ => false) k⟩,
  ⟨"boundary/restart-for-a-prize-is-deterred-by-the-prize-over-the-group-size",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (V D : ℝ) (t : G),
      0 ≤ V → (Fintype.card G : ℝ)⁻¹ * V ≤ D → ∀ (again : G → Bool) (k : ℕ),
        restartValue (prize V t) D again k ≤ restartValue (prize V t) D (fun _ => false) k⟩,
  ⟨"boundary/restart-pays-below-that-deposit",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (V D : ℝ) (t : G),
      1 < Fintype.card G → D < (Fintype.card G : ℝ)⁻¹ * V →
        restartValue (prize V t) D (fun _ => false) 1 <
          restartValue (prize V t) D (retry t) 1⟩,
  ⟨"boundary/restart-miss-probability-shrinks-geometrically-with-the-restarts",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (t : G) (k : ℕ),
      1 - restartValue (prize 1 t) 0 (retry t) k = (1 - (Fintype.card G : ℝ)⁻¹) ^ (k + 1) ∧
        1 - (restarted (retry t) k t).toReal = (1 - (Fintype.card G : ℝ)⁻¹) ^ (k + 1)⟩,
  ⟨"boundary/modulo-five-one-restart-is-below-the-doubling-and-two-above",
    (restarted (retry (0 : ZMod 5)) 1 0).toReal < 2 / 5 ∧
      2 / 5 < (restarted (retry (0 : ZMod 5)) 2 0).toReal⟩,
  ⟨"rerun/a-rule-fixed-across-rounds-gives-the-restart-recursion",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (u : G → ℝ) (D : ℝ)
      (again : G → Bool) (k : ℕ),
      rerunValue u D (fun _ => again) k = restartValue u D again k⟩,
  ⟨"rerun/a-deposit-that-deters-under-exclusion-deters-under-rerun",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (u : G → ℝ) (D : ℝ),
      (∀ g g', u g - u g' ≤ D) → ∀ (rule : ℕ → G → Bool) (k : ℕ),
        rerunValue u D rule k ≤ rerunValue u D (fun _ _ => false) k⟩,
  ⟨"rerun/the-prize-over-the-group-size-deters-rerun-and-not-exclusion",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (V : ℝ) (x t : G),
      0 < V → 1 < Fintype.card G → x ≠ 0 →
        (∀ (rule : ℕ → G → Bool) (k : ℕ),
          rerunValue (prize V t) ((Fintype.card G : ℝ)⁻¹ * V) rule k ≤
            rerunValue (prize V t) ((Fintype.card G : ℝ)⁻¹ * V) (fun _ _ => false) k) ∧
          ∑ h, payoff (prize V t) ((Fintype.card G : ℝ)⁻¹ * V) x (fun _ => false) h <
            ∑ h, payoff (prize V t) ((Fintype.card G : ℝ)⁻¹ * V) x (greedy t) h⟩,
  ⟨"rerun/no-rule-exceeds-the-bound-for-any-set-of-outputs",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (W : Finset G)
      (rule : ℕ → G → Bool) (k : ℕ),
      rerunValue (landsIn W) 0 rule k ≤ 1 - (1 - density W) ^ (k + 1) ∧
        ∑ g ∈ W, (rerunLaw rule k g).toReal ≤ 1 - (1 - density W) ^ (k + 1)⟩,
  ⟨"rerun/withholding-on-every-miss-attains-the-bound",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (W : Finset G) (k : ℕ),
      1 - rerunValue (landsIn W) 0 (retryRule W) k = (1 - density W) ^ (k + 1) ∧
        1 - ∑ g ∈ W, (rerunLaw (retryRule W) k g).toReal = (1 - density W) ^ (k + 1)⟩,
  ⟨"rerun/exclusion-averaged-over-the-withheld-value-equals-one-rerun",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (W : Finset G),
      (Fintype.card G : ℝ)⁻¹ *
          ∑ x, (Fintype.card G : ℝ)⁻¹ * ((hits x (greedyOn W) W).card : ℝ) =
        1 - (1 - density W) ^ 2⟩,
  ⟨"rerun/some-withheld-value-does-as-well-under-exclusion-as-any-rule-with-one-rerun",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (W : Finset G),
      ∃ x : G, ∀ rule : ℕ → G → Bool, rerunValue (landsIn W) 0 rule 1 ≤
        (Fintype.card G : ℝ)⁻¹ * ((hits x (greedyOn W) W).card : ℝ)⟩,
  ⟨"rerun/a-single-target-is-reached-less-often-than-under-exclusion",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x t : G), x ≠ 0 →
      ∀ rule : ℕ → G → Bool, rerunValue (prize 1 t) 0 rule 1 <
        (Fintype.card G : ℝ)⁻¹ * ((hits x (greedy t) {t}).card : ℝ)⟩,
  ⟨"rerun/k-reruns-make-a-target-at-most-k-plus-one-times-as-likely",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (t : G)
      (rule : ℕ → G → Bool) (k : ℕ),
      rerunValue (prize 1 t) 0 rule k ≤ ((k : ℝ) + 1) * (Fintype.card G : ℝ)⁻¹ ∧
        (rerunLaw rule k t).toReal ≤ 1 - (1 - (Fintype.card G : ℝ)⁻¹) ^ (k + 1)⟩,
  ⟨"rerun/modulo-five-two-reruns-are-below-the-colluding-pair",
    ∀ rule : ℕ → ZMod 5 → Bool, rerunValue (prize 1 (0 : ZMod 5)) 0 rule 2 <
      (5 : ℝ)⁻¹ * ((hitsPair (1 : ZMod 5) 2 (greedyPair 0 1 2) {0}).card : ℝ)⟩,
  ⟨"boundary/exclusion-cannot-favour-a-set-the-withheld-value-preserves",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (x : G) (rule : G → Bool)
      (W : Finset G), W.image (fun w => w - x) = W → (hits x rule W).card ≤ W.card⟩,
  ⟨"boundary/one-rerun-favours-every-set-that-is-neither-empty-nor-everything",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (W : Finset G),
      0 < density W → density W < 1 →
        density W < rerunValue (landsIn W) 0 (retryRule W) 1⟩,
  ⟨"boundary/modulo-four-exclusion-leaves-a-half-where-one-rerun-gives-three-quarters",
    (∀ rule : ZMod 4 → Bool, (hits (2 : ZMod 4) rule {0, 2}).card ≤ 2) ∧
      rerunValue (landsIn ({0, 2} : Finset (ZMod 4))) 0
        (retryRule ({0, 2} : Finset (ZMod 4))) 1 = 3 / 4⟩,
  ⟨"rerun/without-withholding-the-output-is-uniform-and-no-round-is-rerun",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ),
      rerunLaw (fun (_ : ℕ) (_ : G) => false) k = PMF.uniformOfFintype G ∧
        rerunRounds (fun (_ : ℕ) (_ : G) => false) k = 0⟩,
  ⟨"rerun/no-rule-causes-more-reruns-than-are-possible",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (rule : ℕ → G → Bool) (k : ℕ),
      0 ≤ rerunRounds rule k ∧ rerunRounds rule k ≤ (k : ℝ)⟩,
  ⟨"rerun/a-default-output-is-forced-where-one-rerun-reaches-no-output-as-often",
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], 1 < Fintype.card G →
      ∀ (d x : G) (rule : ℕ → G → Bool), rerunValue (prize 1 d) 0 rule 1 <
        (Fintype.card G : ℝ)⁻¹ * ((hitsDefault d x (fun _ => true) {d}).card : ℝ)⟩]

abbrev bundle : Verification.Bundle 1 :=
  ⟨model, requirements, List.cons_ne_nil _ _, by decide⟩

/-- Every named requirement of the commit-and-reveal beacon bundle holds for its model. -/
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ _ s rule θ => run_policy s rule θ
  · exact fun _ _ _ _ s rule θ => payoff_policy s rule θ
  · exact fun _ _ _ _ c => honest_uniform c
  · exact fun _ _ _ _ x rule W => hits_card_le x rule W
  · exact fun _ _ _ _ x W => reveal_hits_card x W
  · exact fun _ _ _ _ _ t nonzero => greedy_hits_card nonzero t
  · exact fun _ _ _ _ s θ _ prized free nonzero => bias_doubles s θ prized free nonzero
  · exact fun _ _ _ _ u D bounded x rule h => reveal_dominates u D bounded x rule h
  · exact fun _ _ _ _ s bounded rule θ => reveal_best_among_rules s bounded rule θ
  · exact fun _ _ _ _ s θ _ _ prized nonzero cheap => honest_not_nash s θ prized nonzero cheap
  · exact typical_not_nash
  · exact fun _ _ _ _ _ t nonzero => greedy_target_probability nonzero t
  · exact fun _ _ _ _ _ use x rule E => outcome_at_most_doubles use x rule E
  · exact fun _ _ _ _ f nonneg x rule => loss_at_most_doubles f nonneg x rule
  · exact fun _ _ _ _ s rule θ => output_law s rule θ
  · exact fun _ _ _ _ s bounded θ => reveal_nash s bounded θ
  · exact fun _ _ _ _ _ s θ k staked covered => consumer_composition s θ k staked covered
  · exact fun _ _ _ _ s θ _ _ prized nonneg covered =>
      election_fair_in_equilibrium s θ prized nonneg covered
  · exact fun _ _ _ _ x m nonzero => ⟨greedy_hits_card nonzero m, greedy_victim_card nonzero m,
      fun _ other spared => greedy_bystander_card x m other spared⟩
  · exact fun _ _ _ _ decode c => seed_from_beacon decode LeaderElection.elect c
  · exact fun _ _ _ _ _ value p => reveal_client value p
  · exact fun _ _ _ _ value rule round B => beacon_reply_bound value rule round B
  · exact fun _ _ _ _ d x => default_forced_card d x
  · exact fun _ _ _ _ d x rule W outside => default_elsewhere_card_le d x rule W outside
  · exact fun _ _ _ _ u D bounded d x rule h => default_reveal_dominates u D bounded d x rule h
  · exact fun _ _ _ _ V D d x h miss cheap => default_withholding_pays V D d x h miss cheap
  · exact fun _ _ _ _ x y rule W => hitsPair_card_le x y rule W
  · exact pair_quadruples
  · exact fun _ _ _ _ u D bounded x y rule h => pair_reveal_dominates u D bounded x y rule h
  · exact fun _ _ _ _ V D x _ t nonzero cheap => pair_withholding_pays V D x nonzero t cheap
  · exact fun _ _ _ _ x _ t nonzero =>
      ⟨fun g g' => prize_spread (by norm_num) (by norm_num) t g g',
        pair_withholding_pays 2 (3 / 2) x nonzero t (by norm_num)⟩
  · exact fun _ _ _ _ u D covered again k =>
      le_of_le_of_eq (restart_reveal_best u D covered again k) (restart_never u D k).symm
  · exact fun _ _ _ _ V D t nonneg enough again k =>
      le_of_le_of_eq
        (restart_reveal_best (prize V t) D (fun g => prize_restart_covered nonneg enough t g)
          again k)
        (restart_never (prize V t) D k).symm
  · exact fun _ _ _ _ V D t several cheap => restart_pays V D t several cheap
  · exact fun _ _ _ _ t k => ⟨retry_miss t k, restarted_miss t k⟩
  · exact restart_instance
  · exact fun _ _ _ _ u D again k => rerunValue_const u D again k
  · exact fun _ _ _ _ u D bounded rule k =>
      le_of_le_of_eq (rerun_deterred_of_bounded u D bounded rule k) (rerun_never u D k).symm
  · exact fun _ _ _ _ V _ t positive several nonzero =>
      ⟨fun rule k => le_of_le_of_eq
          ((rerun_deposit_smaller positive several nonzero t).1 rule k)
          (rerun_never (prize V t) _ k).symm,
        (rerun_deposit_smaller positive several nonzero t).2⟩
  · exact fun _ _ _ _ W rule k => ⟨rerun_event_le W rule k, rerunLaw_event_le W rule k⟩
  · exact fun _ _ _ _ W k => ⟨retryRule_miss W k, rerunLaw_retry_miss W k⟩
  · exact fun _ _ _ _ W => exclusion_average W
  · exact fun _ _ _ _ W => exclusion_matches_rerun W
  · exact fun _ _ _ _ _ t nonzero rule => rerun_target_lt_exclusion nonzero t rule
  · exact fun _ _ _ _ t rule k =>
      ⟨rerun_target_le_linear t rule k, rerunLaw_target_le t rule k⟩
  · exact rerun_pair_instance
  · exact fun _ _ _ _ x rule W invariant => hits_invariant_card_le x rule W invariant
  · exact fun _ _ _ _ W present proper => rerun_gains W present proper
  · exact invariant_instance
  · exact fun _ _ _ _ k => ⟨rerunLaw_never k, rerunRounds_never k⟩
  · exact fun _ _ _ _ rule k => rerunRounds_le rule k
  · exact fun _ _ _ _ several d x rule => rerun_target_lt_default several d x rule

end Dovetail.Examples.CommitReveal
