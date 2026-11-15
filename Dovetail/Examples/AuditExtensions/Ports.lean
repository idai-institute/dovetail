import Dovetail.Protocol.OpenRefinement

/-! Extra ports are covered by refinement, even when the interfaces differ.
An observable secret debug reply blocks a purported refinement to an abstraction
that has forgotten that secret. -/
noncomputable section
namespace Dovetail.Examples.AuditExtensions.Ports
open Protocol

abbrev abstractInterface : Interface := ⟨Unit, fun _ => ℕ⟩
abbrev concreteInterface : Interface := ⟨Bool, fun _ => ℕ⟩
abbrev counter : Service abstractInterface where
  State := ℕ
  initial := PMF.pure 0
  invoke _ s := PMF.pure (s + 1, s + 1)
abbrev batchingCounter : Service concreteInterface where
  State := ℕ
  initial := PMF.pure 0
  invoke twice s := let result := if (twice : Bool) = true then s + 2 else s + 1; PMF.pure (result, result)

def batchingRefinement : OpenRefinement batchingCounter counter where
  project := id
  simulateCall twice := if (twice : Bool) = true then .call () (fun _ => .call () .pure) else .call () .pure
  initial := by simp [batchingCounter, counter, PMF.pure_map]
  invoke call s := by
    cases call <;> simp [batchingCounter, counter, Program.eval, PMF.pure_map, Nat.add_assoc]

/-- Clients of either extra port receive the same full state/result law under
simulation. Their complete concrete call/reply transcript is retained too. -/
theorem all_clients {X : Type} (client : Program concreteInterface X) :
    (client.traced.run batchingCounter).map (fun out => (out.1, out.2)) =
      ((client.traced.link batchingRefinement.simulateCall).run counter) :=
  client.traced_refines batchingRefinement

abbrev debugInterface : Interface := ⟨Bool, fun _ => Bool⟩
abbrev noPorts : Interface := ⟨Empty, Empty.elim⟩
abbrev leakingService : Service debugInterface where
  State := Bool
  initial := PMF.pure false
  invoke debug secret := PMF.pure (secret, if (debug : Bool) = true then secret else false)
abbrev secretFreeService : Service noPorts where
  State := Unit
  initial := PMF.pure ()
  invoke impossible := Empty.elim impossible

/-- No simulator over the secret-free abstraction can implement this debug port
for both secret states. This quantifies over *all* proposed simulators. -/
theorem debug_prevents_refinement : ¬ Nonempty (OpenRefinement leakingService secretFreeService) := by
  rintro ⟨R⟩
  have hfalse := R.invoke true false
  have htrue := R.invoke true true
  have unitFalse : R.project false = () := Subsingleton.elim (α := Unit) _ _
  have unitTrue : R.project true = () := Subsingleton.elim (α := Unit) _ _
  simp only [leakingService, PMF.pure_map, if_true, unitFalse, unitTrue] at hfalse htrue
  have impossible := hfalse.trans htrue.symm
  have atFalse := congrArg (fun law : PMF (Unit × Bool) => law ((), false)) impossible
  simp [PMF.pure_apply] at atFalse

/-- Defining an observer through a state projection would miss the leak; an
independently given concrete observer has an impossible preservation obligation. -/
theorem leaked_observer_does_not_factor :
    ¬ ∃ abstractView : Unit → Bool, ∀ secret : Bool, secret = abstractView () := by
  rintro ⟨view, complete⟩
  exact Bool.false_ne_true ((complete false).trans (complete true).symm)
end Dovetail.Examples.AuditExtensions.Ports
