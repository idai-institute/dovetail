import Dovetail.Privacy.PrivateSelection.Scenarios
import Dovetail.Protocol.Verification
import Dovetail.IndependentLaws

noncomputable section
namespace Dovetail.Examples.PrivateSelection
open scoped ENNReal
open Privacy.PrivateSelection
open Privacy.PrivateSelection.Scenarios
open Verification

abbrev PublicResult := Protocol.PrivateService.State (Query Row 3) (Fin 3) × List (Option (Fin 3))

def actual (input : Data) : PMF PublicResult := Protocol.Program.run (service tuning input 2) adaptiveClient

abbrev arena : Arena 1 where
  State := Data × Option PublicResult
  Event := Unit
  Action := fun _ => Unit
  EnvAction := Unit
  PrivateType := fun _ => Data
  View := fun _ => Option PublicResult
  EnvView := Unit
  initial values := PMF.pure (values 0, none)
  step s _ _ := match s.2 with
    | none => (actual s.1).map (fun result => ((s.1, some result), []))
    | some _ => PMF.pure (s, [])
  observe _ h := (History.current h).2
  envObserve _ := ()

def honest : arena.Profile := fun _ _ _ => PMF.pure ()
def environment : arena.Environment := fun _ => PMF.pure ()

theorem actual_arena (values : arena.Types) :
    (arena.run values honest environment 1).map (fun h => (History.current h).2) =
      (actual (values 0)).map some := by
  simp [Arena.run, Arena.next, arena, honest, environment, independent_pure, PMF.pure_bind,
    PMF.pure_map, PMF.map_comp, Function.comp_def, History.current, History.start, History.advance]

def context : OperationalContext arena where
  prior := PMF.pure (fun _ => data)
  environments := {environment}
  environments_nonempty := ⟨environment, rfl⟩
  horizon := 1
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by intros; simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev model : Model 1 := ⟨arena, context, honest,
  "Central private classifier/pattern selection with replacement adjacency on whole records; public fixed candidate universe and public dataset size; exact uniform private tickets with rational integer weights; persistent budget enforced by the service; full public query/reply/refusal transcript and arbitrary client output. Private input and sampler work space, ticket count, allocation size and timing are not public observations. No cryptographic, local-DP, constant-time, generalization or efficient-sampling claim."⟩

def requirements : List (Requirement model) := [
  ⟨"privacy/symbolic-exponential-event-bound", ∀ (Input O : Type) [Fintype O] [Nonempty O]
    (adj : Input → Input → Prop) (score : Input → O → ℝ) scale sensitivity,
    0 ≤ scale → 0 ≤ sensitivity → Sensitive adj score sensitivity →
      Properties.DifferentialPrivacy (2 * scale * sensitivity) 0 adj (release score scale)⟩,
  ⟨"sensitivity/whole-record-replacement", ∀ (N k : ℕ) (Record : Type) (q : Query Record k),
    Sensitive (adjacent (N := N)) (fun input o => (score q input o : ℝ)) 1⟩,
  ⟨"sampling/exact-rational-exponential-law", ∀ (N k : ℕ) (Record : Type) [NeZero k]
    (t : Tuning) (q : Query Record k) (input : Database N Record),
    rationalAnswer t q input = release (fun x o => (score q x o : ℝ)) (Real.log t.base) input⟩,
  ⟨"privacy/all-adaptive-randomized-DSL-clients", ∀ (N k : ℕ) (Record Result : Type) [NeZero k]
    (t : Tuning) (budget : ℕ) (client : Protocol.Program (API Record k) Result),
    Properties.DifferentialPrivacy (Output := Protocol.PrivateService.State (Query Record k) (Fin k) × Result)
      (budget * t.epsilon) 0 (adjacent (N := N))
      (fun input => Protocol.Program.run (service t input budget) client)⟩,
  ⟨"budget/arbitrary-callers-cannot-overspend", ∀ (N k : ℕ) (Record Result : Type) [NeZero k]
    (t : Tuning) (input : Database N Record) budget (client : Protocol.Program (API Record k) Result) out,
    out ∈ (Protocol.Program.run (service t input budget) client).support →
      out.1.log.countP (fun entry => entry.2.isSome) ≤ budget⟩,
  ⟨"accuracy/empirical-score-tail", ∀ (N k : ℕ) (Record : Type) [NeZero k]
    (t : Tuning) (q : Query Record k) (input : Database N Record) reference gap,
    (rationalAnswer t q input).toOuterMeasure {o | (score q input o : ℝ) ≤ score q input reference - gap} ≤
      (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-Real.log t.base * gap))⟩,
  ⟨"semantics/server-sampling-DSL", ∀ (N k : ℕ) (Record : Type) [NeZero k]
    (t : Tuning) (q : Query Record k) (input : Database N Record),
    (Protocol.Program.run (Protocol.commandService () (fun _ _ => ())) (samplerProgram t q input)).map Prod.snd = rationalAnswer t q input⟩,
  ⟨"semantics/actual-arena-public-law", ∀ values,
    (arena.run values honest environment 1).map (fun h => (History.current h).2) = (actual (values 0)).map some⟩,
  ⟨"privacy/concrete-full-query-transcript", Properties.DifferentialPrivacy (2 * tuning.epsilon) 0 adjacent actual⟩,
  ⟨"accuracy/classifier-four-fifths", rationalAnswer tuning classifier data 2 = 4 / 5⟩,
  ⟨"boundary/ticket-total-leak-breaks-DP", ∀ epsilon,
    ¬ Properties.DifferentialPrivacy epsilon 0 (adjacent (N := 6))
      (fun input : Data => PMF.pure (tickets (rationalWeights tuning classifier input)).length)⟩]

abbrev bundle : Bundle 1 := ⟨model, requirements, by simp [requirements], by decide⟩

theorem certificate : Certificate bundle := by
  intro r member
  simp only [bundle, requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ _ => differential_privacy
  · exact fun _ _ _ => sensitivity
  · exact fun _ _ _ _ => rational_exact
  · intro N k Record Result _ t budget client
    exact client_privacy (N := N) t budget client
  · intro N k Record Result _ t input budget client out possible
    exact Protocol.PrivateService.accepted_calls_bounded (fun input q => rationalAnswer t q input) input budget client out possible
  · exact fun _ _ _ _ => rational_accuracy
  · exact fun _ _ _ _ => sampler_interpreter
  · exact actual_arena
  · exact protected_adaptive_client
  · exact accuracy_four_fifths
  · exact ticket_total_leak
end Dovetail.Examples.PrivateSelection
