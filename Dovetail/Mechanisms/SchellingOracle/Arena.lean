import Dovetail.Mechanisms.SchellingOracle.Payoff
import Dovetail.OperationalContext
import Dovetail.BoundedUtility
import Dovetail.IndependentLaws
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-! An arena for one vote of a Schelling-point oracle.

There are `n` voters and one round, in which all vote at once and none sees
another's vote. A voter's private type is the answer it knows; the honest
strategy is to vote it. Payoffs are those of `Payoff`: they depend on the votes
and on the briber's promise, and not on anyone's type. So the true answer
enters only through what the voters choose to do with it.

A deviation is an arbitrary strategy, possibly randomised. Its payoff is
bounded by bounding the payoff of every vote it can lead to.

* If the bribe is at most the reward plus the stake, no strategy earns a voter
  more than the reward. Voters who all cast the same vote earn the reward each,
  so every such profile is a Nash profile: voting the answer one knows, voting
  its opposite, or voting a fixed answer whatever one knows.
* If the bribe is at least the reward plus the stake, every voter voting for
  the target is a Nash profile, and the briber pays nothing in it.
* If the bribe is strictly more than the reward plus the stake and there are at
  least three voters, every voter voting against the target is not a Nash
  profile. In particular honest voting is not one when the briber wants the
  wrong answer.

That voting for the target is best against opponents who randomise is shown in
`Dominant`; the comparison of votes in `Payoff` is for fixed votes of the others. -/
noncomputable section
namespace Dovetail.Mechanisms.SchellingOracle
open scoped BigOperators

variable {n : ℕ}

/-- If there is a voter, the number of voters is at least one. -/
theorem voters_exist (j : Fin n) : 1 ≤ n := by
  have bound := j.isLt
  omega

/-- When every voter votes for the target the briber pays nothing. -/
theorem target_cost (s : Setting) : cost s (fun _ : Fin n => s.target) = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ite_eq_right (fun c => c.2 ?_))
  rw [yes_split (fun _ : Fin n => s.target) i, others_unanimous s.target i]
  exact (unanimous_result n (voters_exist i) s.target).symm

/-- The state: the votes once cast. -/
abbrev Poll (n : ℕ) := Option (Fin n → Bool)

/-- One round: the votes are recorded; after that nothing changes. -/
def proceed : Poll n → (Fin n → Bool) → Poll n
  | none, votes => some votes
  | some cast, _ => some cast

abbrev arena (n : ℕ) : Arena n where
  State := Poll n
  Event := Unit
  Action := fun _ => Bool
  EnvAction := Unit
  PrivateType := fun _ => Bool
  View := fun _ => Unit
  EnvView := Unit
  initial _ := PMF.pure none
  step poll _ votes := PMF.pure (proceed poll votes, [])
  observe _ _ := ()
  envObserve _ := ()

def environment (n : ℕ) : (arena n).Environment := fun _ => PMF.pure ()

/-- A voter's payoff from a state: nothing before the vote, and its payoff from
the votes after it. -/
def worth (s : Setting) (poll : Poll n) (j : Fin n) : ℝ :=
  match poll with
  | none => 0
  | some votes => voterPay s votes j

/-- There are finitely many states, so payoffs are bounded. -/
def ceiling (s : Setting) (j : Fin n) : ℝ := ∑ poll : Poll n, |worth s poll j|

/-- For every setting, voter and poll, the absolute value of the voter's payoff is at most the
arena's ceiling for that voter. -/
theorem worth_bounded (s : Setting) (j : Fin n) (poll : Poll n) :
    |worth s poll j| ≤ ceiling s j :=
  Finset.single_le_sum (f := fun poll : Poll n => |worth s poll j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ poll)

def context (s : Setting) (n : ℕ) : OperationalContext (arena n) where
  prior := PMF.pure (fun _ => true)
  environments := {environment n}
  environments_nonempty := ⟨environment n, rfl⟩
  horizon := 1
  utility := fun _ h j => worth s (History.current h) j
  outside := fun _ _ => 0
  integrable := fun θ σ η _ j =>
    Probability.bounded_summable ((arena n).run θ σ η 1)
      (fun h => worth s (History.current h) j) (ceiling s j)
      (fun h => worth_bounded s j (History.current h))

/-- For any setting and number of voters, the environment is one of the environments of the
operational context. -/
theorem environment_mem (s : Setting) (n : ℕ) : environment n ∈ (context s n).environments :=
  rfl

/-- One round under any profile: the new state comes from the old one by a
round of votes, each of which its voter's strategy can cast. -/
theorem step_support (θ : (arena n).Types) (σ : (arena n).Profile) (h h' : (arena n).Hist)
    (reached : h' ∈ ((arena n).next θ σ (environment n) h).support) :
    ∃ votes : Fin n → Bool, (∀ j, votes j ∈ (σ j (θ j) ()).support) ∧
      History.current h' = proceed (History.current h) votes := by
  obtain ⟨e, _, he⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨a, ha, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp he
  obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  have settled : out ∈ (PMF.pure
      ((proceed (History.current h) a, ([] : List Unit)))).support := ho
  have landed : out = (proceed (History.current h) a, []) :=
    (PMF.mem_support_pure_iff _ _).mp settled
  refine ⟨a, ?_, ?_⟩
  · intro j
    exact independent_support _ a ha j
  · rw [landed] <;> rfl

/-- The vote under any profile: the final state holds votes each of which its
voter's strategy can cast. -/
theorem one_round (θ : (arena n).Types) (σ : (arena n).Profile) (h : (arena n).Hist)
    (reached : h ∈ ((arena n).run θ σ (environment n) 1).support) :
    ∃ votes : Fin n → Bool, (∀ j, votes j ∈ (σ j (θ j) ()).support) ∧
      History.current h = some votes := by
  have outer : h ∈ (((arena n).run θ σ (environment n) 0).bind
      ((arena n).next θ σ (environment n))).support := reached
  obtain ⟨h0, reached0, later⟩ := (PMF.mem_support_bind_iff _ _ _).mp outer
  have began : h0 ∈ ((PMF.pure (none : Poll n)).map History.start).support := reached0
  obtain ⟨poll, opened, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp began
  have empty : poll = none := (PMF.mem_support_pure_iff _ _).mp opened
  subst empty
  obtain ⟨votes, support, final⟩ := step_support θ σ _ h later
  exact ⟨votes, support, final⟩

/-- If every voter's strategy casts one fixed vote at these types, those votes
are the final state. -/
theorem pure_reaches (θ : (arena n).Types) (σ : (arena n).Profile) (votes : Fin n → Bool)
    (plays : ∀ i, σ i (θ i) () = PMF.pure (votes i)) (h : (arena n).Hist)
    (reached : h ∈ ((arena n).run θ σ (environment n) 1).support) :
    History.current h = some votes := by
  obtain ⟨made, support, final⟩ := one_round θ σ h reached
  have same : made = votes := by
    funext i
    have possible := support i
    rw [plays i] at possible
    exact (PMF.mem_support_pure_iff _ _).mp possible
  rw [final, same]

/-- If every voter's strategy casts one fixed vote at these types, each voter's
payoff is its payoff from those votes. -/
theorem pure_payoff (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile)
    (votes : Fin n → Bool) (plays : ∀ i, σ i (θ i) () = PMF.pure (votes i)) (j : Fin n) :
    ((context s n).game θ (environment n) (environment_mem s n)).payoff σ j =
      voterPay s votes j := by
  have constant : ∀ h ∈ ((arena n).run θ σ (environment n) 1).support,
      worth s (History.current h) j = voterPay s votes j := by
    intro h reached
    rw [pure_reaches θ σ votes plays h reached] <;> rfl
  exact Probability.expectation_of_constant_support
    ((arena n).run θ σ (environment n) 1)
    (fun h => worth s (History.current h) j)
    ((context s n).integrable θ σ (environment n) (environment_mem s n) j)
    (voterPay s votes j) constant

/-- If the bribe is at most the reward plus the stake, no strategy earns a voter
more than the reward, whatever the others do. -/
theorem payoff_le_reward (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile)
    (j : Fin n) (small : s.bribe ≤ s.reward + s.stake) :
    ((context s n).game θ (environment n) (environment_mem s n)).payoff σ j ≤ s.reward := by
  have upper : ∀ h ∈ ((arena n).run θ σ (environment n) 1).support,
      worth s (History.current h) j ≤ s.reward := by
    intro h reached
    obtain ⟨votes, _, final⟩ := one_round θ σ h reached
    have bound : worth s (some votes) j ≤ s.reward := voter_le_reward s votes j small
    rw [final]
    exact bound
  exact Probability.expectation_upper ((arena n).run θ σ (environment n) 1)
    (fun h => worth s (History.current h) j)
    ((context s n).integrable θ σ (environment n) (environment_mem s n) j)
    s.reward upper

/-- Voters who all cast the same vote earn the reward each. -/
theorem agreed_payoff (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile) (v : Bool)
    (agree : ∀ i, σ i (θ i) () = PMF.pure v) (j : Fin n) :
    ((context s n).game θ (environment n) (environment_mem s n)).payoff σ j = s.reward :=
  (pure_payoff s θ σ (fun _ : Fin n => v) agree j).trans
    (unanimous_voter s (voters_exist j) v j)

/-- Agreement is an equilibrium, whatever is agreed on. If the bribe is at most
the reward plus the stake, voters who all cast the same vote form a Nash
profile: no voter gains by any strategy, randomised or not. -/
theorem agreed_nash (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile) (v : Bool)
    (agree : ∀ i, σ i (θ i) () = PMF.pure v) (small : s.bribe ≤ s.reward + s.stake) :
    ((context s n).game θ (environment n) (environment_mem s n)).Nash σ := by
  intro j τ
  exact (payoff_le_reward s θ _ j small).trans
    (le_of_eq (agreed_payoff s θ σ v agree j).symm)

/-- The honest strategy: vote the answer one knows. -/
def honest (n : ℕ) : (arena n).Profile := fun _ known _ => PMF.pure known

/-- Vote the opposite of the answer one knows. -/
def contrary (n : ℕ) : (arena n).Profile := fun _ known _ => PMF.pure (!known)

/-- Vote a fixed answer, whatever one knows. -/
def always (n : ℕ) (v : Bool) : (arena n).Profile := fun _ _ _ => PMF.pure v

/-- Honest voters earn what the vote of their types pays. -/
theorem honest_payoff (s : Setting) (θ : (arena n).Types) (j : Fin n) :
    ((context s n).game θ (environment n) (environment_mem s n)).payoff (honest n) j =
      voterPay s θ j :=
  pure_payoff s θ (honest n) θ (fun _ => rfl) j

/-- Below the threshold, voting the truth is a Nash profile when all know it. -/
theorem honest_nash (s : Setting) (truth : Bool) (small : s.bribe ≤ s.reward + s.stake) :
    ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).Nash
      (honest n) :=
  agreed_nash s (fun _ => truth) (honest n) truth (fun _ => rfl) small

/-- Below the threshold, voting the opposite of the truth is a Nash profile
too, and it pays each voter the same. -/
theorem contrary_nash (s : Setting) (truth : Bool) (small : s.bribe ≤ s.reward + s.stake) :
    ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).Nash
      (contrary n) :=
  agreed_nash s (fun _ => truth) (contrary n) (!truth) (fun _ => rfl) small

/-- Below the threshold, voting a fixed answer is a Nash profile whatever the
voters know. -/
theorem always_nash (s : Setting) (θ : (arena n).Types) (v : Bool)
    (small : s.bribe ≤ s.reward + s.stake) :
    ((context s n).game θ (environment n) (environment_mem s n)).Nash (always n v) :=
  agreed_nash s θ (always n v) v (fun _ => rfl) small

/-- Changing one voter's strategy gives that voter the new strategy. -/
theorem change_own (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile) (i : Fin n)
    (τ : (arena n).Strategy i) :
    ((context s n).game θ (environment n) (environment_mem s n)).change σ i τ i = τ := by
  first
    | exact @Function.update_self _ _ _ i τ σ
    | simp [StrategicGame.change]

/-- Changing one voter's strategy leaves the others' as they were. -/
theorem change_other (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile)
    {i j : Fin n} (other : j ≠ i) (τ : (arena n).Strategy i) :
    ((context s n).game θ (environment n) (environment_mem s n)).change σ i τ j = σ j := by
  first
    | exact @Function.update_of_ne _ _ _ _ _ other τ σ
    | simp [StrategicGame.change, other]

/-- If the bribe is at least the reward plus the stake and the others all vote
for the target, no strategy earns a voter more than the reward. -/
theorem target_deviation_bound (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile)
    (j : Fin n) (others : ∀ i, i ≠ j → σ i (θ i) () = PMF.pure s.target)
    (large : s.reward + s.stake ≤ s.bribe) :
    ((context s n).game θ (environment n) (environment_mem s n)).payoff σ j ≤ s.reward := by
  have upper : ∀ h ∈ ((arena n).run θ σ (environment n) 1).support,
      worth s (History.current h) j ≤ s.reward := by
    intro h reached
    obtain ⟨made, support, final⟩ := one_round θ σ h reached
    have rest : ∀ i, i ≠ j → made i = s.target := by
      intro i other
      have possible := support i
      rw [others i other] at possible
      exact (PMF.mem_support_pure_iff _ _).mp possible
    have below : voterPay s made j ≤ voterPay s (fun _ : Fin n => s.target) j :=
      target_vote_dominant s made (fun _ : Fin n => s.target) j rest rfl large
    have top : voterPay s (fun _ : Fin n => s.target) j = s.reward :=
      unanimous_voter s (voters_exist j) s.target j
    have bound : worth s (some made) j ≤ s.reward := below.trans (le_of_eq top)
    rw [final]
    exact bound
  exact Probability.expectation_upper ((arena n).run θ σ (environment n) 1)
    (fun h => worth s (History.current h) j)
    ((context s n).integrable θ σ (environment n) (environment_mem s n) j)
    s.reward upper

/-- The attack is an equilibrium. If the bribe is at least the reward plus the
stake, voters who all vote for the target form a Nash profile. -/
theorem target_nash (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile)
    (aim : ∀ i, σ i (θ i) () = PMF.pure s.target) (large : s.reward + s.stake ≤ s.bribe) :
    ((context s n).game θ (environment n) (environment_mem s n)).Nash σ := by
  intro j τ
  have others : ∀ i, i ≠ j →
      ((context s n).game θ (environment n) (environment_mem s n)).change σ j τ i (θ i) () =
        PMF.pure s.target := by
    intro i other
    rw [change_other s θ σ other τ]
    exact aim i
  exact (target_deviation_bound s θ _ j others large).trans
    (le_of_eq (agreed_payoff s θ σ s.target aim j).symm)

/-- At or above the threshold, always voting for the target is a Nash profile
whatever the voters know. -/
theorem always_target_nash (s : Setting) (θ : (arena n).Types)
    (large : s.reward + s.stake ≤ s.bribe) :
    ((context s n).game θ (environment n) (environment_mem s n)).Nash (always n s.target) :=
  target_nash s θ (always n s.target) (fun _ => rfl) large

/-- The attack is free. When all vote for the target, the votes that stand at
the end cost the briber nothing. -/
theorem target_run_free (s : Setting) (θ : (arena n).Types) (σ : (arena n).Profile)
    (aim : ∀ i, σ i (θ i) () = PMF.pure s.target) (h : (arena n).Hist)
    (reached : h ∈ ((arena n).run θ σ (environment n) 1).support) :
    ∃ votes : Fin n → Bool, History.current h = some votes ∧ cost s votes = 0 :=
  ⟨fun _ => s.target, pure_reaches θ σ (fun _ : Fin n => s.target) aim h reached,
    target_cost s⟩

/-- The strategy that casts a fixed vote. -/
def insist (n : ℕ) (j : Fin n) (v : Bool) : (arena n).Strategy j := fun _ _ => PMF.pure v

/-- With at least three voters who all vote against the target, a voter who
switches to the target loses the stake and earns the bribe. -/
theorem switch_payoff (s : Setting) (θ : (arena n).Types) (three : 3 ≤ n)
    (σ : (arena n).Profile) (against : ∀ i, σ i (θ i) () = PMF.pure (!s.target))
    (j : Fin n) :
    ((context s n).game θ (environment n) (environment_mem s n)).payoff
      (((context s n).game θ (environment n) (environment_mem s n)).change σ j
        (insist n j s.target)) j = -s.stake + s.bribe := by
  have plays : ∀ i,
      ((context s n).game θ (environment n) (environment_mem s n)).change σ j
        (insist n j s.target) i (θ i) () =
        PMF.pure (if i = j then s.target else !s.target) := by
    intro i
    by_cases own : i = j
    · have value : (if i = j then s.target else !s.target) = s.target := ite_eq_left own
      rw [value, own, change_own s θ σ j (insist n j s.target)] <;> rfl
    · have value : (if i = j then s.target else !s.target) = !s.target := ite_eq_right own
      rw [value, change_other s θ σ own (insist n j s.target)]
      exact against i
  have earned := pure_payoff s θ _ (fun i => if i = j then s.target else !s.target) plays j
  have own : (if j = j then s.target else !s.target) = s.target := ite_eq_left rfl
  have rest : ∀ i, i ≠ j → (if i = j then s.target else !s.target) = !s.target :=
    fun i other => ite_eq_right other
  have paid : voterPay s (fun i => if i = j then s.target else !s.target) j =
      -s.stake + s.bribe :=
    switch_voter s three (fun i => if i = j then s.target else !s.target) j own rest
  exact earned.trans paid

/-- Above the threshold, voting against the target is not an equilibrium. If
the bribe is strictly more than the reward plus the stake and there are at
least three voters, voters who all vote against the target do not form a Nash
profile. -/
theorem against_not_nash (s : Setting) (θ : (arena n).Types) (three : 3 ≤ n)
    (σ : (arena n).Profile) (against : ∀ i, σ i (θ i) () = PMF.pure (!s.target))
    (strict : s.reward + s.stake < s.bribe) :
    ¬ ((context s n).game θ (environment n) (environment_mem s n)).Nash σ := by
  intro nash
  have room : 0 < n := by omega
  have gained := nash ⟨0, room⟩ (insist n ⟨0, room⟩ s.target)
  have switched := switch_payoff s θ three σ against ⟨0, room⟩
  have stayed := agreed_payoff s θ σ (!s.target) against ⟨0, room⟩
  have bound : -s.stake + s.bribe ≤ s.reward :=
    (le_of_eq switched.symm).trans (gained.trans (le_of_eq stayed))
  linarith

/-- Above the threshold, honest voting is not an equilibrium when the briber
wants the wrong answer. -/
theorem honest_not_nash (s : Setting) (truth : Bool) (three : 3 ≤ n)
    (wanted : s.target = !truth) (strict : s.reward + s.stake < s.bribe) :
    ¬ ((context s n).game (fun _ => truth) (environment n) (environment_mem s n)).Nash
      (honest n) := by
  have against : ∀ i : Fin n,
      honest n i ((fun _ : Fin n => truth) i) () = PMF.pure (!s.target) := by
    intro i
    rw [wanted, Bool.not_not] <;> rfl
  exact against_not_nash s (fun _ => truth) three (honest n) against strict

end Dovetail.Mechanisms.SchellingOracle
