import Dovetail.OneShot
import Dovetail.Utility
import Dovetail.Examples.Vickrey
import Dovetail.Examples.PostedPrice
import Dovetail.Examples.Congestion
import Dovetail.Examples.Sybil

noncomputable section
namespace Dovetail.Examples.Integration
open scoped BigOperators

/-- The auction's strategic outcome is the actual utility distribution of its
    simultaneous-submission arena, for every admissible pure report profile. -/
theorem auction_execution (values reports : Vickrey.Bids) (i : Fin 4) :
    (((OneShot.arena (Vickrey.game values).toReal).run
      (OneShot.types (Vickrey.game values).toReal)
      (OneShot.pureProfile (Vickrey.game values).toReal reports)
      (OneShot.environment (Vickrey.game values).toReal) 1).map History.current).map
      (fun state => OneShot.utility (Vickrey.game values).toReal state i) =
      PMF.pure ((Vickrey.game values).toReal.payoff reports i) :=
  OneShot.utility_law (Vickrey.game values).toReal reports i

/-- Randomizing a report cannot improve on truth telling either. -/
theorem auction_randomized_truthful (v : Vickrey.Bid) (reports : Vickrey.Bids) (i : Fin 4)
    (deviation : PMF Vickrey.Bid) :
    FiniteUtility.expected deviation
      (fun d => (Vickrey.utility v (Function.update reports i d) i : ℝ)) ≤
      (Vickrey.utility v (Function.update reports i v) i : ℝ) := by
  apply FiniteUtility.upper
  intro d
  exact Rat.cast_le.mpr (Vickrey.dominant_truthful v reports i d)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem congestion_equilibria : ∀ r : Congestion.Routes,
    Congestion.game.Nash r ↔ Congestion.loadA r = 2 ∨ Congestion.loadA r = 3 := by
  unfold RationalGame.Nash RationalGame.change Congestion.game
  decide +kernel

theorem unique_sybil_equilibrium : ∀ s : Sybil.Strategies,
    Sybil.game.Nash s ↔ s = Sybil.threeEach := by
  unfold RationalGame.Nash RationalGame.change Sybil.game
  decide +kernel
end Dovetail.Examples.Integration
