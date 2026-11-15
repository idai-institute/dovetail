import Dovetail.Protocol.ConcurrentSafety
import Dovetail.Protocol.Script
import Dovetail.Protocol.Verification
namespace Dovetail.Examples.ConcurrentMailbox
open Protocol Concurrent
noncomputable def service := commandService () (fun _ (_ : Unit) => ())
abbrev Task := Code (commandInterface Unit) ℕ ℕ

def exchange : Task := .newChannel fun channel =>
  .spawn (.send channel 7 (fun accepted => .done (if accepted then 7 else 0))) fun child =>
    .join child fun result => .receive channel fun message =>
      .done (result.getD 0 + message.getD 0)

def schedule : List ℕ := [0,0,0,1,1,0,0,0]

noncomputable def result := (execute service (initial service () [exchange]) schedule).map
  (fun state => (state.completed 0, state.completed 1, state.nextTask, state.nextChannel))
theorem actual_exchange : result = PMF.pure (some 14, some 7, 2, 1) := by
  simp [result, execute, schedule, initial, exchange, step, resume, service, PMF.pure_bind, PMF.pure_map]

def guess : Task := .send 0 99 (fun accepted => .done (if accepted then 1 else 0))
def creator : Task := .newChannel (fun _ => .done 0)
theorem guessed_channel_rejected :
    (execute service (initial service () [creator, guess]) [0,1,1]).map
      (fun state => (state.completed 1, state.queues 0)) = PMF.pure (some 0, []) := by
  simp [execute, initial, creator, guess, step, resume, service, PMF.pure_bind, PMF.pure_map]

def countdown : Task := .iterate 3 (fun value => .done (value - 1)) (fun value => decide (0 < value)) .done

theorem actual_loop : (execute service (initial service () [countdown]) [0,0,0,0]).map
    (fun state => state.completed 0) = PMF.pure (some 0) := by
  simp [execute, initial, countdown, step, resume, Code.bind, service, PMF.pure_bind, PMF.pure_map]
noncomputable def runtime := arena service 1 (fun _ => exchange)
noncomputable def honest : runtime.Profile := fun _ _ view =>
  PMF.pure (if view.1 = 1 then (0 : ℕ) else if (view.2 1).isSome then (0 : ℕ) else (1 : ℕ))
noncomputable def environment : runtime.Environment := fun _ => PMF.pure (0 : Fin 1)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem honest_completion (values : runtime.Types) :
    (runtime.run values honest environment 7).map (fun h => (History.current h).completed 0) = PMF.pure (some 14) := by
  simp [Arena.run, Arena.next, runtime, arena, honest, environment, independent_pure,
    PMF.pure_bind, PMF.pure_map, PMF.map_comp, Function.comp_def,
    service, commandService, step, initial, principalStep, exchange, resume,
    History.current, History.start, History.advance]
noncomputable def context : OperationalContext runtime where
  prior := PMF.pure (fun _ => ())
  environments := Set.univ
  environments_nonempty := ⟨environment, Set.mem_univ _⟩
  horizon := 7
  utility := fun _ _ _ => 0
  outside := fun _ _ => 0
  integrable := by intros; simpa only [mul_zero] using (summable_zero : Summable (fun _ : runtime.Hist => (0 : ℝ)))
noncomputable abbrev model : Verification.Model 1 := ⟨runtime, context, honest,
  "Concurrent theoretical runtime: dynamic tasks and fresh channel capabilities, explicit delegation, parent-only joins, public task-allocation count, owner-checked scheduling. Service calls are ideal; no fairness or secrecy from scheduling metadata is assumed."⟩
noncomputable def requirements : List (Verification.Requirement model) := [
  ⟨"safety/all-arena-allocation-freshness", model.StateInvariant (Fresh service)⟩,
  ⟨"liveness/actual-honest-fork-join", ∀ values,
    (runtime.run values honest environment 7).map (fun h => (History.current h).completed 0) = PMF.pure (some 14)⟩,
  ⟨"semantics/scheduled-mailbox-exchange", result = PMF.pure (some 14, some 7, 2, 1)⟩,
  ⟨"capabilities/guessed-channel-rejected", (execute service (initial service () [creator, guess]) [0,1,1]).map
    (fun state => (state.completed 1, state.queues 0)) = PMF.pure (some 0, [])⟩,
  ⟨"semantics/iterated-countdown", (execute service (initial service () [countdown]) [0,0,0,0]).map
    (fun state => state.completed 0) = PMF.pure (some 0)⟩,
  ⟨"capabilities/unauthorized-principal-stutters", ∀ (state : State service ℕ ℕ) principal actor,
    state.owner actor ≠ some principal → principalStep service state principal actor = PMF.pure state⟩,
  ⟨"capabilities/fresh-name-unowned", ∀ (state : State service ℕ ℕ), Fresh service state →
    ∀ actor, state.nextChannel ∉ state.capabilities actor⟩,
  ⟨"safety/arbitrary-code-and-schedules", ∀ (roots : List Task) (actors : List ℕ),
    ∀ final ∈ (execute service (initial service () roots) actors).support, Fresh service final⟩]
noncomputable abbrev bundle : Verification.Bundle 1 := ⟨model, requirements, by simp [requirements], by decide⟩
theorem certificate : Verification.Certificate bundle := by
  intro requirement member
  change requirement ∈ requirements at member
  simp only [requirements, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro values profile env _ time
    exact all_arena_fresh service 1 (fun _ => exchange) values profile env time
  · exact honest_completion
  · exact actual_exchange
  · exact guessed_channel_rejected
  · exact actual_loop
  · exact unauthorized_principal service
  · exact fresh_channel_unowned service
  · intro roots actors
    exact execute_fresh service _ actors (initial_fresh service () roots)
end Dovetail.Examples.ConcurrentMailbox
