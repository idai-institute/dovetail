import Dovetail.Protocol.Process
import Dovetail.Protocol.Script
import Dovetail.Protocol.Verification
import Dovetail.Sampling
import Dovetail.AdaptivePrivacy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A binary survey client releases its true bit on three of four uniform seeds
and the opposite bit on the fourth. The collector sees only released bits. The
random seed remains local; a cryptographic RNG implementation is not supplied. -/
noncomputable section
namespace Dovetail.Examples.UseCases.RandomizedResponse
open scoped ENNReal

def randomize (input : Bool) (seed : Fin 4) : Bool := if seed = 0 then !input else input
def response (input : Bool) : PMF Bool := Sampling.law (randomize input)
def service := Protocol.commandService ([] : List Bool) (fun log report => log ++ [report])
def client (input : Bool) : Protocol.Program (Protocol.commandInterface Bool) Unit :=
  .sample 4 (PMF.uniformOfFintype (Fin 4)) (fun seed => .call (randomize input seed) (fun _ => .pure ()))
def transcript (input : Bool) : PMF (List Bool) := (Protocol.Program.run service (client input)).map Prod.fst

theorem actual_transcript (input : Bool) : transcript input = (response input).map (fun report => [report]) := by
  simp [transcript, Protocol.Program.run, Protocol.Program.eval, service, Protocol.commandService,
    client, response, Sampling.law, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, Function.comp_def,
    PMF.map_bind, PMF.pure_map]
  rfl

theorem finite_ratio : ∀ input input' output : Bool,
    Sampling.count (randomize input) output ≤ 3 * Sampling.count (randomize input') output := by decide +kernel

theorem signal_counts : ∀ input : Bool,
    Sampling.count (randomize input) input = 3 ∧ Sampling.count (randomize input) (!input) = 1 := by decide +kernel

theorem privacy : Properties.DifferentialPrivacy (Real.log 3) 0 (fun _ _ : Bool => True) response := by
  constructor
  · exact Real.log_nonneg (by norm_num)
  · intro input input' _ event
    have likelihood := fun output => Sampling.likelihood_of_counts
      (randomize input) (randomize input') 3 output (finite_ratio input input' output)
    have bound := Sampling.event_bound likelihood event
    simpa only [response, Real.exp_log (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat, Nat.cast_ofNat, add_zero] using bound

theorem transcript_privacy : Properties.DifferentialPrivacy (Real.log 3) 0 (fun _ _ : Bool => True) transcript := by
  have bound := Properties.differential_postprocess (fun _ _ : Bool => True) response
    (fun report => [report]) (Real.log 3) 0 privacy
  simpa only [← actual_transcript] using bound

def pairedReleases (input : Bool) : PMF (List Bool × List Bool) :=
  (transcript input).bind (fun first => (transcript input).map (fun second => (first, second)))

theorem two_release_privacy : Properties.DifferentialPrivacy (Real.log 3 + Real.log 3) 0
    (fun _ _ : Bool => True) pairedReleases :=
  Properties.differential_adaptive_transcript (fun _ _ : Bool => True) transcript
    (fun input _ => transcript input) (Real.log 3) (Real.log 3) transcript_privacy (fun _ => transcript_privacy)

theorem accuracy (input : Bool) : response input input = 3 / 4 := by
  rw [response, Sampling.law_apply, (signal_counts input).1]
  norm_num

theorem raw_release_has_no_finite_DP (epsilon : ℝ) :
    ¬ Properties.DifferentialPrivacy epsilon 0 (fun _ _ : Bool => True) (fun b => PMF.pure b) := by
  intro claim
  have bound := claim.2 true false trivial {true}
  simpa using bound

abbrev arena : Arena 1 where
  State := Option Bool
  Event := Unit
  Action := fun _ => Option Bool
  EnvAction := Unit
  PrivateType := fun _ => Bool
  View := fun _ => Option Bool
  EnvView := Unit
  initial _ := PMF.pure none
  step state _ actions := PMF.pure (state.or (actions 0), [])
  observe _ h := History.current h
  envObserve _ := ()
def honest : arena.Profile := fun _ input _ => (response input).map some
def environment : arena.Environment := fun _ => PMF.pure ()

theorem actual_arena (values : arena.Types) :
    (arena.run values honest environment 1).map History.current = (response (values 0)).map some := by
  simp [Arena.run, Arena.next, arena, honest, environment, independent,
    PMF.pure_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    History.current, History.start, History.advance, PMF.pure_map]
  rfl

def context : OperationalContext arena where
  prior := (PMF.uniformOfFintype Bool).map (fun b => fun _ => b)
  environments := {environment}
  environments_nonempty := ⟨environment, rfl⟩
  horizon := 1
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by
    intros
    simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))
abbrev model : Verification.Model 1 := ⟨arena, context, honest,
  "One survey participant, one binary report, independent private uniform seed in Fin 4, public collector log and no seed leakage; the model proves exact information-theoretic randomized response, not a physical random-number generator."⟩

def requirements : List (Verification.Requirement model) := [
  ⟨"semantics/DSL-collector-transcript", ∀ input, transcript input = (response input).map (fun report => [report])⟩,
  ⟨"semantics/actual-arena-law", ∀ values,
    (arena.run values honest environment 1).map History.current = (response (values 0)).map some⟩,
  ⟨"privacy/sampler-epsilon-log-three", Properties.DifferentialPrivacy (Real.log 3) 0 (fun _ _ : Bool => True) response⟩,
  ⟨"privacy/actual-collector-transcript", Properties.DifferentialPrivacy (Real.log 3) 0 (fun _ _ : Bool => True) transcript⟩,
  ⟨"privacy/two-release-composition", Properties.DifferentialPrivacy (Real.log 3 + Real.log 3) 0
    (fun _ _ : Bool => True) pairedReleases⟩,
  ⟨"accuracy/three-quarters-correct", ∀ input, response input input = 3 / 4⟩,
  ⟨"boundary/raw-release-no-finite-DP", ∀ epsilon,
    ¬ Properties.DifferentialPrivacy epsilon 0 (fun _ _ : Bool => True) (fun b => PMF.pure b)⟩]
abbrev bundle : Verification.Bundle 1 := ⟨model, requirements, by simp [requirements], by decide⟩
theorem certificate : Verification.Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact actual_transcript
  · exact actual_arena
  · exact privacy
  · exact transcript_privacy
  · exact two_release_privacy
  · exact accuracy
  · exact raw_release_has_no_finite_DP
end Dovetail.Examples.UseCases.RandomizedResponse
