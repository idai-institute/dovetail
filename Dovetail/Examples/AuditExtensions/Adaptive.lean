import Dovetail.Protocol.AdaptiveThreat

/-! Operational counterexamples: reacting to the honest action within a round;
choosing a corruption target after a public announcement; erasing before exposure
versus erasing after a secret has entered retained attacker memory. -/
noncomputable section
namespace Dovetail.Examples.AuditExtensions.Adaptive
open Protocol.Adaptive

-- keep: Participant zero knows a private bit. Participant one must guess its action.
abbrev guessing : Machine 2 where
  Input := Bool
  State := Bool × Bool
  Action _ := Bool
  LocalView _ := Bool
  Leak _ := Unit
  Public := Unit
  EnvAction := Unit
  EnvView := Unit
  RoundSignal := Bool
  initial secret := PMF.pure (secret, false)
  localView i state := if i = 0 then state.1 else false
  honest _ view := PMF.pure view
  publicView _ := ()
  expose _ _ := ()
  envObserve _ := ()
  signal _ actions := actions 0
  step state _ actions := PMF.pure (state.1, actions 0 == actions 1)

def guessingContext (timing : Timing) : guessing.Context where
  initiallyCorrupt := {1}
  budget := 1
  initial_budget := by decide +kernel
  timing := timing
  active _ := true
  idle _ := false
  environments := {fun _ => PMF.pure ()}
  environments_nonempty := ⟨_, rfl⟩

def echo : guessing.Policy Unit := guessing.staticPolicy
  (fun _ => PMF.pure ()) (fun _ signal _ => PMF.pure (fun _ => signal.getD false, ()))

/-- Exactly the same attack wins for either private bit when it can rush. -/
theorem rushing_wins (secret : Bool) :
    (guessing.run (guessingContext .rushing) echo (fun _ => PMF.pure ()) secret 1).map
      (fun w => w.state.2) = PMF.pure true := by
  cases secret <;>
    simp [Machine.run, Machine.startWorld, Machine.next, Machine.finish, Machine.staticPolicy,
      Machine.admit, Machine.roundSignal, guessingContext, echo, guessing, independent_pure,
      PMF.pure_map]

/-- In simultaneous timing the honest action is unavailable and this attack
fails on the private bit `true`. A timing change is a substantive threat change. -/
theorem simultaneous_fails :
    (guessing.run (guessingContext .simultaneous) echo (fun _ => PMF.pure ()) true 1).map
      (fun w => w.state.2) = PMF.pure false := by
  simp [Machine.run, Machine.startWorld, Machine.next, Machine.finish, Machine.staticPolicy,
    Machine.admit, Machine.roundSignal, guessingContext, echo, guessing, independent_pure,
    PMF.pure_map]

structure VaultState where
  announced : Bool
  holder : Fin 2
  contents : Option Bool

abbrev vault (eraseBeforeAnnouncement : Bool) : Machine 2 where
  Input := Fin 2 × Bool
  State := VaultState
  Action _ := Unit
  LocalView _ := Unit
  Leak _ := Option Bool
  Public := Option (Fin 2)
  EnvAction := Unit
  EnvView := Unit
  RoundSignal := Unit
  initial input := PMF.pure ⟨false, input.1, some input.2⟩
  localView _ _ := ()
  honest _ _ := PMF.pure ()
  publicView state := if state.announced then some state.holder else none
  expose i state := if i = state.holder then state.contents else none
  envObserve _ := ()
  signal _ _ := ()
  step state _ _ := PMF.pure
    ⟨true, state.holder,
      if state.announced || eraseBeforeAnnouncement then none else state.contents⟩

def vaultContext (erase : Bool) : (vault erase).Context where
  initiallyCorrupt := ∅
  budget := 1
  initial_budget := by decide +kernel
  timing := .simultaneous
  active _ := true
  idle _ := ()
  environments := {fun _ => PMF.pure ()}
  environments_nonempty := ⟨_, rfl⟩

/-- The corruption target comes from a *previous* public announcement. The move
can read only contents actually exposed by the runtime's admitted corruption. -/
def targetHolder (erase : Bool) : (vault erase).Policy (Option Bool) where
  initial _ := PMF.pure none
  corrupt observation memory := PMF.pure
    (match observation.1 with | none => ∅ | some holder => {holder}, memory)
  move observation _ memory := PMF.pure
    (fun _ => (), match observation.1 with
      | none => memory
      | some holder => (observation.2.2 holder).getD none)

theorem adaptive_exposure (holder : Fin 2) (secret : Bool) :
    ((vault false).run (vaultContext false) (targetHolder false) (fun _ => PMF.pure ())
      (holder, secret) 2).map (fun w => (w.corrupted, w.state.contents, w.memory)) =
        PMF.pure ({holder}, none, some secret) := by
  simp [Machine.run, Machine.startWorld, Machine.next, Machine.finish, Machine.observe,
    Machine.admit, vaultContext, targetHolder, vault, independent_pure, PMF.pure_map]

/-- The identical attack learns nothing when the contents are erased before
it can choose the target. This does not erase the already published holder. -/
theorem pre_exposure_erasure (holder : Fin 2) (secret : Bool) :
    ((vault true).run (vaultContext true) (targetHolder true) (fun _ => PMF.pure ())
      (holder, secret) 2).map (fun w => (w.corrupted, w.state.contents, w.memory)) =
        PMF.pure ({holder}, none, none) := by
  simp [Machine.run, Machine.startWorld, Machine.next, Machine.finish, Machine.observe,
    Machine.admit, vaultContext, targetHolder, vault, independent_pure, PMF.pure_map]

/-- A fixed corruption of the other participant exposes no secret, even after
the holder is announced. The adaptive attack above works for either holder. -/
theorem fixed_wrong_holder (holder fixed : Fin 2) (secret : Bool) (different : fixed ≠ holder) :
    ((vault false).observe {fixed} ⟨true, holder, some secret⟩).2.2 fixed = some none := by
  simp [Machine.observe, vault, different]
end Dovetail.Examples.AuditExtensions.Adaptive
