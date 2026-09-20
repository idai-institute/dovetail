import Dovetail.GameTheory
import Dovetail.Temporal

noncomputable section
namespace Dovetail

/-- A forward simulation for trace properties. Time-preserving simulation is used
    here; stuttering refinement needs an explicit time correspondence for liveness. -/
structure Simulation {C A : Type*} (cInit : C → Prop) (cStep : C → C → Prop)
    (aInit : A → Prop) (aStep : A → A → Prop) where
  abstract : C → A
  initial : ∀ c, cInit c → aInit (abstract c)
  step : ∀ c d, cStep c d → aStep (abstract c) (abstract d)

theorem Simulation.execution {C A : Type*} {cInit : C → Prop} {cStep : C → C → Prop}
    {aInit : A → Prop} {aStep : A → A → Prop}
    (sim : Simulation cInit cStep aInit aStep) {ρ : Trace C}
    (hρ : Temporal.Execution cInit cStep ρ) :
    Temporal.Execution aInit aStep (sim.abstract ∘ ρ) :=
  ⟨sim.initial _ hρ.1, fun t => sim.step _ _ (hρ.2 t)⟩

/-- Strategic refinement represents *every concrete deviation* by an abstract
    deviation, and controls both deviating and honest payoffs. Honest trace
    equivalence alone is insufficient to transport equilibria. -/
structure StrategicRefinement {Player : Type} (C A : StrategicGame Player)
    (c : C.Profile) (a : A.Profile) (deviationError honestError : ℝ) where
  deviationError_nonneg : 0 ≤ deviationError
  honestError_nonneg : 0 ≤ honestError
  represent : (i : Player) → C.Strategy i → A.Strategy i
  deviation_bound : ∀ i τ,
    C.payoff (C.change c i τ) i ≤ A.payoff (A.change a i (represent i τ)) i + deviationError
  honest_bound : ∀ i, A.payoff a i ≤ C.payoff c i + honestError

theorem StrategicRefinement.transport {Player : Type} {C A : StrategicGame Player}
    {c : C.Profile} {a : A.Profile} {δD δH ε : ℝ}
    (sim : StrategicRefinement C A c a δD δH) (h : A.EpsilonNash ε a) :
    C.EpsilonNash (ε + δD + δH) c := by
  constructor
  · linarith [h.1, sim.deviationError_nonneg, sim.honestError_nonneg]
  · intro i τ
    have hd := sim.deviation_bound i τ
    have ha := h.2 i (sim.represent i τ)
    have hh := sim.honest_bound i
    linarith

end Dovetail
