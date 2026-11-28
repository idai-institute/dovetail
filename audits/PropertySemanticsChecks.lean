import Dovetail.Properties.Trace
import Dovetail.Privacy.AdaptiveSpecification
import Dovetail.Protocol.Assurance
import Dovetail.Mechanisms.Sealed
import Dovetail.Finance.Stablecoin.Collateral

/-! Small semantic witnesses for PROPERTY_SEMANTICS_RECHECK_2026-10-12.md.
These are audit artifacts, not production imports or production proof counts.
Run with the repository's process-tree resource limiter. -/
noncomputable section
namespace DovetailPropertySemanticsAudit
open Dovetail
open scoped Classical

-- keep: Persistence alone does not exclude two different final values for one key.
theorem finality_allows_conflict :
    Properties.Finality (fun (_ : Unit) (_ : Unit) (_ : Bool) => True) (fun _ => ()) := by
  intro t u _ k v _
  trivial

-- keep: The atomicity predicate is a statewise invariant, not stable resolution.
theorem atomicity_allows_reversal :
    Properties.Atomicity (fun _ : Unit => (Set.univ : Set Unit))
      (fun s _ _ => s = true) (fun _ s => s = true) (fun _ s => s = false)
      (fun t => decide (0 < t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t tx
    by_cases h : decide (0 < t) = true
    · exact Or.inl (fun _ _ => h)
    · exact Or.inr (fun _ _ => h)
  · intro t tx i _ h
    exact h
  · intro t tx h i _
    exact h
  · intro t tx h
    simp only [h, Bool.false_eq_true, not_false_eq_true, implies_true, and_self]

theorem reversal_really_aborts_then_commits :
    decide (0 < (0 : Nat)) = false ∧ decide (0 < (1 : Nat)) = true := by decide

-- keep: Every numbered update reaches both replicas, but the views stay one apart.
def laggedView (time : Nat) (replica : Bool) : Nat := if replica then time else time + 1

theorem every_update_delivered (update : Nat) :
    ∃ time, ∀ later ≥ time, ∀ replica, update ≤ laggedView later replica := by
  refine ⟨update, ?_⟩
  intro later h replica
  cases replica <;> simp only [laggedView, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem eventual_consistency_rejects_lagged_delivery :
    ¬ Properties.EventualConsistency Set.univ laggedView (fun t => t) := by
  rintro ⟨time, h⟩
  have impossible := h time le_rfl true (Set.mem_univ _) false (Set.mem_univ _)
  simp [laggedView] at impossible

-- keep: Two uniformly selected rows have equal single-coordinate laws, but the pair
-- reveals the secret. This is the finite table used in the privacy finding.
def leakedTranscript (secret random : Bool) : Bool × Bool := (random, xor random secret)

theorem equal_snapshot_tables :
    List.Perm ([false, true].map fun r => (leakedTranscript false r).1)
      ([false, true].map fun r => (leakedTranscript true r).1) ∧
    List.Perm ([false, true].map fun r => (leakedTranscript false r).2)
      ([false, true].map fun r => (leakedTranscript true r).2) := by decide +kernel

theorem transcript_recovers_secret (secret random : Bool) :
    xor (leakedTranscript secret random).1 (leakedTranscript secret random).2 = secret := by
  cases secret <;> cases random <;> rfl

-- keep: The chosen coalition interface need not contain an ordinary unilateral move.
def profitableGame : StrategicGame Unit where
  Strategy _ := Bool
  payoff profile _ := if profile () then 1 else 0

def emptyDeviations : CoalitionModel profitableGame where
  Deviation _ := Empty
  payoff _ _ d _ := nomatch d

theorem empty_deviations_resistant (k : Nat) :
    emptyDeviations.NoMemberGain k (fun _ => false) := by
  intro C _ d
  exact Empty.elim d

theorem nevertheless_not_nash : ¬ profitableGame.Nash (fun _ => false) := by
  intro h
  have bad := h () true
  simp [profitableGame, StrategicGame.change] at bad
  norm_num at bad

-- keep: Subject-independent certificates can be extracted without deployment facts.
theorem assurance_implies_closed_certificate {n : Nat} {B : Verification.Bundle n}
    (a : Verification.Assurance B) : Verification.Certificate B := by
  obtain ⟨subject, valid⟩ := a.inhabited
  exact a.certify subject (fun p hp _ => valid p hp)

-- keep: Zero-normalized IR alone does not compare participation with abstention.
def paidAbstention : Mechanisms.Sealed 1 where
  Private := Unit
  Report := Unit
  Outcome := Option Unit
  settle reports := reports 0
  utility _ outcome _ := if outcome = none then 1 else 0
  recommend _ _ := .submit ()

theorem zero_ir_holds : paidAbstention.IndividuallyRational := by
  intro values i
  change (0 : ℚ) ≤ (if (some () : Option Unit) = none then 1 else 0)
  simp

theorem abstention_strictly_better :
    paidAbstention.reportUtility (fun _ => ()) (fun _ => some ()) 0 <
      paidAbstention.reportUtility (fun _ => ()) (fun _ => none) 0 := by
  change (if (some () : Option Unit) = none then (1 : ℚ) else 0) <
    (if (none : Option Unit) = none then 1 else 0)
  simp

-- keep: A price-band premise, not a connection to a mint/redeem execution.
theorem no_arbitrage_iff_price_band (price friction : Real) :
    Finance.Stablecoin.Collateral.NoArbitrage price friction ↔
      1 - friction ≤ price ∧ price ≤ 1 + friction := by
  unfold Finance.Stablecoin.Collateral.NoArbitrage
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

-- keep: Exact blame from traces requires counterfactual repairs to be trace-invariant.
theorem accountability_requires_identifiability {Player S : Type}
    (M : Properties.RepairModel Player S) (blamed : Trace S → Set (Finset Player))
    (h : Properties.CounterfactualAccountability M blamed)
    (actual other : (i : Player) → M.Behavior i) (same : M.execute actual = M.execute other)
    (C : Finset Player) : M.MinimalRepair actual C ↔ M.MinimalRepair other C := by
  rw [← h.2 actual C, ← h.2 other C, same]

-- keep: Equality of initial observable laws automatically gives equality at time zero.
theorem initial_law_determines_time_zero {n : Nat}
    (M : Protocol.Adaptive.Machine n) (R : M.Request)
    {Memory : Type} (attack : M.Policy Memory) (environment : M.Environment)
    (x y : M.Input) (same : Privacy.initialObservation R x = Privacy.initialObservation R y) :
    (M.run R.toContext attack environment x 0).map M.observation =
      (M.run R.toContext attack environment y 0).map M.observation := by
  let lift : M.Observation → PMF (M.Observation ×
      List (M.Observation × Option M.RoundSignal) × Memory) := fun observation =>
    (attack.initial observation).map fun memory => (observation, [(observation, none)], memory)
  have eq := congrArg (fun law => law.bind lift) same
  simpa only [Privacy.initialObservation, PMF.bind_map, Function.comp_def,
    Protocol.Adaptive.Machine.run, Protocol.Adaptive.Machine.startWorld,
    PMF.map_bind, PMF.map_comp, Protocol.Adaptive.Machine.observation, lift] using eq

theorem time_zero_release_is_automatic {n : Nat}
    {M : Protocol.Adaptive.Machine n} {R : M.Request}
    (P : Privacy.AdaptiveReleasePolicy R) (onlyZero : ∀ t, P.protects t → t = 0) :
    P.Confidential := by
  intro Memory attack environment _ time _ x _ y _ relation
  rcases relation with ⟨promised, _, same⟩
  have eq := onlyZero time promised
  subst time
  exact initial_law_determines_time_zero M R attack environment x y same

end DovetailPropertySemanticsAudit

open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if name.getRoot == `DovetailPropertySemanticsAudit && !info.isUnsafe then
      let (_, nextState) := ((CollectAxioms.collect name).run env).run state
      state := nextState
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected property-audit axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Property semantic witness axiom audit passed for {checked} declarations."
