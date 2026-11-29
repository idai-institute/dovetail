import Dovetail.Examples.SealedAuction
import Dovetail.Examples.Congestion
import Dovetail.Properties.Transactions

/-! Semantic distinctions requested by the GDoc follow-ups. These witnesses use
actual arena runs and the existing auction/implementation callers. -/
noncomputable section
namespace Dovetail.Tests.GDocFollowups
open Properties Temporal
open scoped Classical

def Nondecreasing (ρ : Trace ℕ) : Prop := ∀ t, ρ t ≤ ρ (t + 1)

theorem nondecreasing_is_safety : Safety Nondecreasing := by
  intro ρ bad
  obtain ⟨t, ht⟩ := not_forall.mp bad
  refine ⟨t + 2, ?_⟩
  intro τ shared good
  apply ht
  rw [shared t (by omega), shared (t + 1) (by omega)]
  exact good t

/-- Every constant trace is nondecreasing, forcing any putative state predicate
to accept every natural number; it would then also accept a decreasing trace. -/
theorem nondecreasing_not_state_only :
    ¬ ∃ I : ℕ → Prop, ∀ ρ, Nondecreasing ρ ↔ StateInvariant I ρ := by
  rintro ⟨I, equivalent⟩
  have all : ∀ n, I n := fun n => (equivalent (fun _ => n)).mp (fun _ => le_rfl) 0
  have bad := (equivalent (fun t => if t = 0 then 1 else 0)).mpr (fun _ => all _)
  have impossible := bad 0
  norm_num at impossible

/-- Every finite all-false prefix can still be extended to reach true. -/
theorem eventual_true_not_safety : ¬ Safety (Eventually (fun b : Bool => b = true)) := by
  intro safety
  obtain ⟨length, bad⟩ := safety (fun _ => false) (by simp [Eventually])
  apply bad (fun t => decide (length ≤ t))
  · intro t ht
    simp [Nat.not_le.mpr ht]
  · exact ⟨length, by simp⟩

/-- Each step emits an event without changing the state. -/
abbrev eventArena : Arena 1 where
  State := Unit
  Event := Unit
  Action _ := Unit
  EnvAction := Unit
  PrivateType _ := Unit
  View _ := Unit
  EnvView := Unit
  initial _ := PMF.pure ()
  step _ _ _ := PMF.pure ((), [()])
  observe _ _ := ()
  envObserve _ := ()

def emit : eventArena.Profile := fun _ _ _ => PMF.pure ()
def service : eventArena.Environment := fun _ => PMF.pure ()
abbrev context : OperationalContext eventArena where
  prior := PMF.pure (fun _ => ())
  environments := {service}
  environments_nonempty := ⟨service, rfl⟩
  horizon := 2
  utility _ _ _ := 0
  outside _ _ := 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : eventArena.Hist => (0 : ℝ)))

abbrev model : Verification.Model 1 := ⟨eventArena, context, emit, "One event per round; constant state."⟩
def once : eventArena.Hist := History.advance (History.start ()) () (fun _ => ()) ((), [()])
def twice : eventArena.Hist := History.advance once () (fun _ => ()) ((), [()])

theorem two_round_law : eventArena.run (fun _ => ()) emit service 2 = PMF.pure twice := by
  simp [Arena.run, Arena.next, eventArena, emit, service, independent_pure,
    PMF.pure_bind, PMF.pure_map, once, twice]

theorem state_invariant_misses_history_violation :
    model.StateInvariant (fun s => s = ()) ∧
    ¬ model.HistorySafety (fun _ h => (History.events h).length ≤ 1) := by
  constructor
  · intro θ σ η hη t h hh
    exact (show (History.current h : Unit) = () from Subsingleton.elim _ _)
  · intro good
    have supported : twice ∈ (eventArena.run (fun _ => ()) emit service 2).support := by
      rw [two_round_law]
      simp
    have impossible := good (fun _ => ()) emit service rfl 2 twice supported
    norm_num [twice, once, History.events, History.advance, History.start] at impossible

example (I : eventArena.State → Prop) : model.StateInvariant I ↔
    model.HistorySafety (fun _ h => I (History.current h)) := Iff.rfl

abbrev raisedOutside : Verification.Model 4 :=
  { Examples.Auction.verificationModel with
    context := { Examples.Auction.context with outside := fun _ _ => 1 } }

example : Examples.Auction.verificationModel.IndividuallyRational :=
  Examples.Auction.individual_rationality

/-- The very same arbitrary-private-memory incentive proof survives the change. -/
example : raisedOutside.Incentive (fun _ => .silence) 0 := Examples.Auction.memory_incentives

theorem raised_outside_rejects_participation : ¬ raisedOutside.IndividuallyRational := by
  intro ir
  have impossible := ir (fun _ => (0 : Examples.Auction.Bid)) Examples.Auction.service rfl 0
  change (1 : ℝ) ≤ (Examples.Auction.context.game (fun _ => (0 : Examples.Auction.Bid))
    Examples.Auction.service (by rfl)).payoff Examples.Auction.honest 0 at impossible
  rw [Examples.Auction.honest_payoff] at impossible
  have zero : Examples.Auction.reportUtility (0 : Examples.Auction.Bid) (fun _ => some 0) 0 = 0 := by
    decide +kernel
  change (1 : ℝ) ≤ (Examples.Auction.reportUtility 0 (fun _ => some 0) 0 : ℝ) at impossible
  rw [zero] at impossible
  norm_num at impossible

/-- A trace can recover permanently after revoking an earlier completion. -/
theorem eventual_stability_allows_revocation :
    EventuallyAlways (fun t : ℕ => t ≠ 1) id ∧
    ¬ IrreversibleCompletion (fun t : ℕ => t ≠ 1) id := by
  constructor
  · exact ⟨2, fun u le => by dsimp; omega⟩
  · intro completion
    exact completion.2 0 1 (by decide) (by decide) rfl

example : IrreversibleCompletion (fun t : ℕ => 2 ≤ t) id := by
  refine ⟨⟨2, le_rfl⟩, persistent_of_step ?_⟩
  intro t ht
  exact Nat.le_trans ht (Nat.le_succ t)

/-- `Termination` rejects a completion that is later revoked. -/
theorem termination_rejects_revocation :
    ¬ Termination (fun t : ℕ => t ≠ 1) id := by
  intro completion
  exact completion.2 0 1 (by decide) (by decide) rfl

example : Termination (fun t : ℕ => 2 ≤ t) id := by
  refine ⟨⟨2, le_rfl⟩, persistent_of_step ?_⟩
  intro t ht
  exact Nat.le_trans ht (Nat.le_succ t)

example : Examples.Congestion.requirement.Weak ∧ ¬ Examples.Congestion.requirement.Full :=
  ⟨Examples.Congestion.weak_implementation, Examples.Congestion.not_full_implementation⟩

def noEquilibrium : Implementation.Specification (Outcome := ℕ) Examples.Congestion.game.toReal :=
  { Examples.Congestion.requirement with equilibrium := fun _ => False }

example : ¬ noEquilibrium.Full := by
  rintro ⟨⟨σ, impossible⟩, _⟩
  exact impossible

end Dovetail.Tests.GDocFollowups
