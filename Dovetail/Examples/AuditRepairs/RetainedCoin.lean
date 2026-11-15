import Dovetail.ControllerLift
import Dovetail.Sampling
import Dovetail.ThreatContext

/-! A private fair bit is sampled once and reused in two rounds. The second
action has the same bit although the original public observation is always Unit.
The candidate is an ordinary profile in a requester-fixed memory lift. -/
noncomputable section
namespace Dovetail.Examples.AuditRepairs.RetainedCoin
open Verification

abbrev base : Arena 1 where
  State := List Bool
  Event := Unit
  Action _ := Bool
  EnvAction := Unit
  PrivateType _ := Unit
  View _ := Unit
  EnvView := Unit
  initial _ := PMF.pure []
  step s _ a := PMF.pure (s ++ [a 0], [])
  observe _ _ := ()
  envObserve _ := ()

def seed (_ : Fin 1) (_ : Unit) : PMF Bool := PMF.uniformOfFintype Bool
def schedule : base.Activation := ⟨fun _ _ => true, fun _ => false⟩
def controllers : base.ControllerProfile (fun _ => Bool) := fun i =>
  ⟨seed i, fun _ _ memory => PMF.pure (memory, memory)⟩
abbrev arena := base.controllerArena (fun _ => Bool) seed schedule
def honest : arena.Profile := base.controllerProfile (fun _ => Bool) seed schedule controllers
def service : base.Environment := fun _ => PMF.pure ()

theorem controller_two_rounds (θ : base.Types) :
    (base.runControllers θ controllers service schedule 2).map
      (fun w => History.current w.1) = (PMF.uniformOfFintype Bool).map (fun b => [b, b]) := by
  simp [Arena.runControllers, Arena.controllerNext, Arena.controllerInitial,
    base, controllers, seed, service, schedule, independent, Fin.cons,
    PMF.pure_bind, PMF.pure_map, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    ← PMF.bind_pure_comp, History.current, History.start, History.advance, Function.comp_def]

theorem retained_law (θ : arena.Types) :
    (arena.run θ honest service 2).map (fun h => History.current (History.current h).1) =
      (PMF.uniformOfFintype Bool).map (fun b => [b, b]) := by
  have bridge := base.controllerArena_run (fun _ => Bool) seed schedule controllers
    (fun _ => rfl) θ service 2
  have projected := congrArg (fun law => law.map (fun w => History.current w.1)) bridge
  calc
    _ = (base.runControllers θ controllers service schedule 2).map
      (fun w => History.current w.1) := by
        simpa only [PMF.map_comp, Function.comp_def, honest] using projected
    _ = _ := controller_two_rounds θ

abbrev context : OperationalContext arena where
  prior := PMF.pure (fun _ => ())
  environments := {service}
  environments_nonempty := ⟨service, rfl⟩
  horizon := 2
  utility _ _ _ := 0
  outside _ _ := 0
  integrable := by intros; simpa only [mul_zero] using (summable_zero : Summable (fun _ : arena.Hist => (0 : ℝ)))

abbrev request : FixedInterfaceRequest 1 where
  arena := arena
  context := context
  substrate := "Private fair initialization and owner-only retained memory; two reliable synchronous rounds. No privacy of the publicly emitted bits is claimed."
  required σ := ∀ θ, (arena.run θ σ service 2).map
    (fun h => History.current (History.current h).1) =
      (PMF.uniformOfFintype Bool).map (fun b => [b, b])

def model := request.model honest
def bundle := request.specification.bundle model
theorem certificate : Certificate bundle := request.certificate honest retained_law
end Dovetail.Examples.AuditRepairs.RetainedCoin
