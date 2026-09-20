import Dovetail.GameTheory

namespace Dovetail.StrategicGame
/-- Strategy replacement is independent of the equality decision procedure used
    by a concrete player type. This also avoids reducing concrete probability laws
    just to compare two equivalent dependent updates. -/
theorem change_eq_update {Player : Type} [DecidableEq Player] (G : StrategicGame Player)
    (profile : G.Profile) (i : Player) (deviation : G.Strategy i) :
    G.change profile i deviation = Function.update profile i deviation := by
  funext j
  by_cases h : j = i
  · subst j; simp [change]
  · simp [change, h]
end Dovetail.StrategicGame
