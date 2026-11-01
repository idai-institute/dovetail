import Dovetail.Mechanisms.Sealed

/-! Concrete deviations can be executed as well as quantified over. This bridge
lets examples exhibit counterexamples using the actual arena output distribution. -/
noncomputable section
namespace Dovetail.Mechanisms.Sealed
open scoped Classical
variable {n : ℕ} (M : Sealed n)

def fixedProfile (messages : Fin n → Message M.Report) : M.arena.Profile :=
  fun i _ _ => PMF.pure (messages i)

theorem fixed_law (values : M.arena.Types) (messages : Fin n → Message M.Report) :
    (M.arena.run values (M.fixedProfile messages) M.service 2).map History.current =
      PMF.pure (M.finalState (fun i => decode (messages i))) := by
  simp [Arena.run, Arena.next, arena, fixedProfile, service, independent_pure,
    PMF.pure_bind, PMF.pure_map, PMF.map_comp, Function.comp_def,
    transition, initial, finalState, view, outcome, admit,
    History.current, History.start, History.advance]

theorem fixed_utility_law (values : M.arena.Types) (messages : Fin n → Message M.Report) (i : Fin n) :
    (M.arena.run values (M.fixedProfile messages) M.service 2).map
      (fun h => M.terminalUtility values (History.current h) i) =
    PMF.pure (M.reportUtility values (fun j => decode (messages j)) i) := by
  have law := congrArg (PMF.map (fun s => M.terminalUtility values s i)) (M.fixed_law values messages)
  simpa only [PMF.map_comp, Function.comp_def, PMF.pure_map, terminalUtility, finalState,
    outcome, if_pos rfl, ↓reduceIte, Option.elim_some, reportUtility] using law
end Dovetail.Mechanisms.Sealed
