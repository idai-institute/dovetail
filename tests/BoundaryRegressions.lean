import Dovetail.Examples.TheoreticalAssumptions
import Dovetail.Protocol.Network
import Dovetail.Primitives.Hardware
import Dovetail.Properties.Privacy
import Dovetail.Protocol.AuditBackend

/-! Checked boundaries of the integrity/sealing primitives and the basic
stateless network arena. Stateful asynchronous scheduling is provided separately
by Protocol.Async; these witnesses prevent stronger claims about this interface. -/
noncomputable section
namespace BoundaryRegressions
open Dovetail

namespace Hardware
open Dovetail.Examples.TheoreticalAssumptions

/-- All five registered predicates permit secret-dependent version increases. -/
def versionLeak : Platform := {reference with interfere := fun state _ =>
  {state with cell := {state.cell with version := state.cell.version + state.cell.value}}}

theorem all_registered_premises_hold :
    ∀ premise ∈ premises, premise.holds versionLeak := by
  intro premise member
  simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro state attack
    exact Nat.le_add_right _ _
  · exact fun _ _ same => congrArg Prod.snd same
  · exact fun _ _ time _ => ⟨time, le_rfl, le_rfl, rfl⟩

def low : Protected := ⟨0, ⟨0, 0⟩⟩
def high : Protected := ⟨0, ⟨0, 1⟩⟩

theorem all_packages_still_allow_a_transition_leak :
    hardwarePackage.Holds versionLeak ∧ confidentialPackage.Holds versionLeak ∧
    responsivePackage.Holds versionLeak ∧
    (low.code, low.cell.version) = (high.code, high.cell.version) ∧
    versionLeak.observe low = versionLeak.observe high ∧
    versionLeak.observe (versionLeak.interfere low 0) ≠
      versionLeak.observe (versionLeak.interfere high 0) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · exact fun p hp _ => all_registered_premises_hold p hp
  · exact fun p hp _ => all_registered_premises_hold p hp
  · exact fun p hp _ => all_registered_premises_hold p hp
  · decide

/-- The restore success bit identifies a binary secret in one query. -/
def restoreGuess (secret : Bool) : PMF Bool :=
  (Primitives.sealing secret).initial.bind fun state =>
    ((Primitives.sealing secret).interfere state false).map (fun out => out.2.1.2)

theorem restore_guess_recovers_secret (secret : Bool) :
    restoreGuess secret = PMF.pure (!secret) := by
  cases secret <;> simp [restoreGuess, Primitives.sealing, PMF.pure_map]

theorem sealing_is_not_confidential :
    ¬ Properties.PerfectPrivacy restoreGuess (fun _ _ => True) := by
  intro privacy
  have equal := privacy false true trivial
  rw [restore_guess_recovers_secret, restore_guess_recovers_secret] at equal
  have atoms := congrArg (fun p : PMF Bool => p true) equal
  simp at atoms
end Hardware

namespace Scheduling
abbrev channels : ChannelSystem (Fin 2) Unit where
  Message _ := Unit
  maySend _ _ := True
  mayReceive _ _ := True

abbrev network := Protocol.Network.arena channels

theorem scheduler_has_no_recall (environment : network.Environment)
    (left right : network.Hist) :
    environment (network.envObserve left) = environment (network.envObserve right) := rfl

/-- A blind but stateful scheduler can choose 0 then 1; this interface cannot. -/
theorem deterministic_round_robin_is_unrepresentable :
    ¬ ∃ environment : network.Environment,
      environment () = PMF.pure (0 : Fin 2) ∧ environment () = PMF.pure (1 : Fin 2) := by
  rintro ⟨environment, first, second⟩
  have equal := first.symm.trans second
  have atoms := congrArg (fun p : PMF (Fin 2) => p 0) equal
  simp at atoms

def counters : network.ControllerProfile (fun _ => ℕ) := fun _ =>
  ⟨fun _ => PMF.pure 0, fun _ _ memory => PMF.pure (.idle, memory + 1)⟩
def allActive : network.Activation := ⟨fun _ _ => true, fun _ => .idle⟩
def onlyZero : network.Environment := fun _ => PMF.pure (0 : Fin 2)

/-- Port 1 does not execute a network action, but all-active controller composition
still updates its private memory. Hidden asynchronous steps need a separate phase. -/
theorem unselected_port_counts_a_global_step :
    (network.controllerNext (fun _ => ()) counters onlyZero allActive
      (History.start (Protocol.Network.initial channels), fun _ => 0)).map
      (fun world => world.2 1) = PMF.pure 1 := by
  simp [Arena.controllerNext, network, Protocol.Network.arena, onlyZero, allActive,
    counters, independent_pure, PMF.pure_bind, PMF.pure_map, PMF.map_comp,
    Function.comp_def]
end Scheduling

end BoundaryRegressions

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut count : Nat := 0
  let mut state : NameSet × NameSet := ({}, {})
  for (name, info) in env.constants.toList do
    if name.getRoot == `BoundaryRegressions && !info.isUnsafe then
      match (Dovetail.Verification.AuditBackend.collectAxioms env.toKernelEnv name).run state with
      | .error message => throwError message
      | .ok (_, next) => state := next
      for ax in state.2 do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      count := count + 1
  logInfo m!"Boundary regression dependency check passed for {count} safe declarations."
