import Dovetail.Core
import Dovetail.GameTheory

noncomputable section
namespace Dovetail.OneShot
variable {n : ℕ} (G : StrategicGame (Fin n))

/-- A one-round simultaneous mechanism embedded in the original protocol arena.
    Invalid bids must already have an explicit outcome in the mechanism's payoff rule.
    This ideal mechanism provides private simultaneous submission and atomic settlement. -/
abbrev arena : Arena n where
  State := Option G.Profile
  Event := Unit
  Action := G.Strategy
  EnvAction := Unit
  PrivateType := fun _ => Unit
  View := fun _ => Unit
  EnvView := Unit
  initial := fun _ => PMF.pure none
  step := fun state _ actions => PMF.pure (state.or (some actions), [])
  observe := fun _ _ => ()
  envObserve := fun _ => ()

def pureProfile (profile : G.Profile) : (arena G).Profile := fun i _ _ => PMF.pure (profile i)
def types : (arena G).Types := fun _ => ()
def environment : (arena G).Environment := fun _ => PMF.pure ()

theorem state_law (profile : G.Profile) :
    ((arena G).run (types G) (pureProfile G profile) (environment G) 1).map History.current =
      PMF.pure (some profile) := by
  simp [Arena.run, Arena.next, arena, types, pureProfile, environment, independent_pure,
    History.current, History.start, History.advance, PMF.map_comp, PMF.pure_map, Function.comp_def]

def utility (state : (arena G).State) (i : Fin n) : ℝ := match state with
  | none => 0
  | some profile => G.payoff profile i

theorem utility_law (profile : G.Profile) (i : Fin n) :
    (((arena G).run (types G) (pureProfile G profile) (environment G) 1).map History.current).map
      (fun s => utility G s i) = PMF.pure (G.payoff profile i) := by
  rw [state_law]
  exact PMF.pure_map _ _
end Dovetail.OneShot
