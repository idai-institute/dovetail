import Dovetail.Examples.AuctionControllers
import Dovetail.Principals
import Dovetail.Controllers
import Dovetail.Properties.Trace
import Dovetail.Properties.Histories
import Dovetail.Properties.Protocol
import Dovetail.Bayesian
import Dovetail.Resources
import Dovetail.Examples.HTTPSCorrespondence
import Dovetail.Protocol.AuditBackend

namespace Dovetail.SemanticRegressions
open scoped Classical

def changingDecision (t : ℕ) (_ : Fin 2) : Option Bool := some (t != 0)

theorem changed_decisions_rejected :
    ¬ Properties.Agreement Set.univ changingDecision (fun t => t) := by
  intro h
  have bad := h 0 1 0 (Set.mem_univ _) 1 (Set.mem_univ _) false true rfl rfl
  cases bad

def aborted (_ : Unit) (s : Bool) : Prop := s = true
def retainedEffect (_ : Bool) (_ : Unit) (_ : Fin 2) : Prop := True

theorem effects_after_abort_rejected :
    ¬ Properties.Atomicity (fun _ : Unit => (Set.univ : Set (Fin 2)))
      retainedEffect (fun _ _ => True) aborted (fun _ => true) := by
  intro h
  exact (h.2.2.2 0 () rfl).2 0 (Set.mem_univ _) trivial

theorem unpublished_blame_rejected :
    ¬ Properties.Accountability
      (fun _ : Trace Bool => ({()} : Set Unit))
      (fun _ => (∅ : Set Unit)) (fun _ _ => True)
      (fun _ => True) ({fun _ => false} : Set (Trace Bool)) := by
  intro h
  obtain ⟨t, _, e, he, _⟩ := h.2.2 (fun _ => false) (by simp) 0 trivial
  exact he

noncomputable abbrev badBayesianGame : BayesianGame Unit where
  PrivateType := fun _ => Unit
  Strategy := fun _ => Bool
  payoff _ profile _ := if profile () then 1 else 0

noncomputable instance : Fintype badBayesianGame.Types :=
  inferInstanceAs (Fintype (Unit → Unit))

noncomputable def bayesianContext : badBayesianGame.Context where
  law := PMF.pure (fun _ => ())
  integrable := fun _ _ _ _ => (hasSum_fintype _).summable

theorem losing_policy_rejected :
    ¬ badBayesianGame.BayesianIC bayesianContext 0 (fun _ _ => false) := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  intro h
  have supported : bayesianContext.toPrior.Supported () () :=
    ⟨fun _ => (), rfl, by
      change (fun _ : Unit => ()) ∈ (PMF.pure (fun _ : Unit => ())).support
      simp⟩
  have bad := h.2 () () supported (fun _ => true)
  have honest := bayesianContext.interim_constant () () supported (fun _ _ => false) 0
    (by intro θ; rfl)
  have deviating := bayesianContext.interim_constant () () supported
    (Function.update (fun _ _ => false) () (fun _ => true)) 1
    (by intro θ; simp [badBayesianGame, BayesianGame.atType])
  simp only [Function.update_eq_const_of_subsingleton] at bad deviating
  linarith

def writeOp : Properties.Operation Nat Unit Bool Bool := ⟨0, (), true, 0, some (0, true)⟩
def readOp : Properties.Operation Nat Unit Bool Bool := ⟨1, (), false, 0, some (0, false)⟩
def staleHistory := [writeOp, readOp]

theorem tied_timestamps_rejected (legal : List (Unit × Bool × Bool) → Prop) :
    ¬ Properties.Linearizable 0 legal staleHistory := by
  intro h
  have bad := h.1.2.1 writeOp (by simp [staleHistory]) 0 true rfl
  exact (Nat.lt_irrefl 0) bad

-- keep: The repair still accepts an ordinary sequential write/read history.
def goodWrite : Properties.Operation Nat Unit Bool Bool := ⟨0, (), true, 0, some (1, true)⟩
def goodRead : Properties.Operation Nat Unit Bool Bool := ⟨1, (), false, 2, some (3, true)⟩
def goodWriteDone : Properties.Completed Nat Unit Bool Bool := ⟨0, (), true, true, 0, 1⟩
def goodReadDone : Properties.Completed Nat Unit Bool Bool := ⟨1, (), false, true, 2, 3⟩

theorem sequential_history_accepted :
    Properties.Linearizable 3 (fun xs => xs = [((), true, true), ((), false, true)])
      [goodWrite, goodRead] := by
  refine ⟨?_, [goodWriteDone, goodReadDone], [goodWriteDone, goodReadDone], ?_, List.Perm.refl _, rfl, ?_⟩
  · simp [Properties.WellFormed, Properties.EventPositions, goodWrite, goodRead]
  · simp [Properties.IsCompletion, goodWrite, goodRead, goodWriteDone, goodReadDone]
  · simp only [Properties.RespectsRealTime, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    intro a ha b hb ht
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · norm_num [goodWriteDone] at ht
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, rfl, rfl⟩
    · norm_num [goodWriteDone, goodReadDone] at ht
    · norm_num [goodReadDone] at ht

theorem empty_environments_rejected {n : ℕ} (A : Arena n) (honest : A.Profile) (k : ℕ) :
    ¬ A.ByzantineCorrect honest ∅ k (fun _ _ => False) ∧
    ¬ A.FiniteConfidentiality honest ∅ (fun _ _ => True) id := by
  simp [Arena.ByzantineCorrect, Arena.FiniteConfidentiality]

theorem query_retains_private_memory :
    (Resources.transition [.query 0 0] (Resources.initialConfig [true]) []).tape.rightBits = [true] ∧
    (Resources.initialConfig [true]).queryTape.serialize = [] := by decide

theorem forged_handshake_without_server_rejected :
    Examples.HTTPS.handshakeStep [] (.client 0 false false
      (some ⟨true, false, false⟩) (some ⟨true, false, false⟩)) = [.idle] := by decide

theorem actual_server_handshake_accepted :
    Examples.HTTPS.handshakeRun [.server false, .client 0 false false
      (some ⟨true, false, false⟩) (some ⟨true, false, false⟩)] =
      [.running ⟨true, false, false⟩, .commit ⟨true, false, false⟩] := by decide

end Dovetail.SemanticRegressions

namespace Dovetail.SemanticRegressions
open Examples
noncomputable abbrev probeArena : Arena 2 where
  State := Bool × Bool
  Event := Unit
  Action := fun _ => Bool
  EnvAction := Unit
  PrivateType := fun _ => Bool
  View := fun _ => Bool
  EnvView := Unit
  initial θ := PMF.pure (θ 0, false)
  step s _ actions := PMF.pure ((s.1, if actions 1 then s.1 else false), [])
  observe _ h := (History.current h).2
  envObserve _ := ()

def attacker : Set (Fin 2) := {1}
noncomputable def honestProbeProfile : probeArena.Profile := fun _ _ _ => PMF.pure false
noncomputable def probeEnvironment : probeArena.Environment := fun _ => PMF.pure ()
noncomputable def probing : probeArena.CoalitionPolicy attacker Unit where
  initial _ := PMF.pure ()
  move _ _ _ := PMF.pure (fun _ => true, ())

theorem active_probe_rejected :
    ¬ probeArena.ActiveConfidentiality honestProbeProfile {probeEnvironment} attacker
      (fun _ _ => True) (fun _ => true) (fun _ => false) := by
  intro privacy
  let θ₀ : probeArena.Types := fun _ => false
  let θ₁ : probeArena.Types := fun i => i == 0
  have same : ∀ i : attacker, θ₀ i.val = θ₁ i.val := by
    intro i
    have hi : i.val = 1 := i.property
    simp [θ₀, θ₁, hi]
  have h := privacy.2 Unit probing probeEnvironment (by simp) 1 θ₀ θ₁ trivial same
  have observed := congrArg (fun p => p.map (fun v => v.2.1 ⟨1, rfl⟩)) h
  simp [Arena.runCoalition, Arena.coalitionInitial, Arena.coalitionNext,
    Arena.coalitionView, probeArena, probing, probeEnvironment, honestProbeProfile,
    independent_pure, attacker, θ₀, θ₁, History.current, History.advance,
    PMF.map_comp] at observed
  simp [PMF.pure_map, Function.comp_def, Arena.coalitionView, History.start, History.current] at observed
  have bad := congrArg (fun p : PMF Bool => p false) observed
  simp at bad
end Dovetail.SemanticRegressions

namespace Dovetail.SemanticRegressions
open Examples.Auction

theorem empty_stateful_environments_rejected {n : ℕ} (A : Arena n)
    (honest : A.Profile) (k : ℕ) (active : A.Hist → Bool) (idle : (i : Fin n) → A.Action i) :
    ¬ A.StatefulByzantineCorrect honest ∅ k active idle (fun _ _ => False) := by
  simp [Arena.StatefulByzantineCorrect]

def coalitionOwned : Ownership Bool Unit := ⟨{()}, fun _ => false⟩
def transferredToOutsider : Ownership Bool Unit := ⟨{()}, fun _ => true⟩

theorem unsolicited_ownership_transfer_rejected :
    ¬ coalitionOwned.AdmissibleChange transferredToOutsider {false} := by
  intro h
  have bad := h.2.2 () (by simp [coalitionOwned])
    (by simp [transferredToOutsider]) (by simp [coalitionOwned])
  simp [transferredToOutsider] at bad

theorem auction_abstention_is_not_zero_bid :
    chooseWinner (fun _ => none) = none ∧
    chooseWinner (fun _ => some 0) = some 0 := by decide

theorem auction_retry_and_abort_cannot_replace :
    admit (admit none (.submit 0 2)) (.submit 1 3) = some (0, 2) ∧
    admit (admit none (.submit 0 2)) .abort = some (0, 2) := by decide

theorem auction_needs_service (a : Player → Action) :
    transition initial false a = initial := rfl

theorem query_reply_does_not_overwrite_secret :
    let c := Resources.transition [.query 0 0] (Resources.initialConfig [true]) [false]
    c.tape.rightBits = [true] ∧ c.replyTape.rightBits = [false] := by decide

end Dovetail.SemanticRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if (`Dovetail.SemanticRegressions).isPrefixOf name && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, nextState) => state := nextState
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      checked := checked + 1
  logInfo m!"Axiom audit passed for {checked} safe semantic regression declarations."
