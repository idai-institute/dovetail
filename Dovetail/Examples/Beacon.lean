import Dovetail.Prelude
import Dovetail.Sampling

namespace Dovetail.Examples.Beacon

def xorCoins (coins : Fin 4 → Bool) : Bool :=
  ((List.finRange 4).map coins).foldl Bool.xor false

theorem honest_coin_counts : ∀ b, Sampling.count xorCoins b = 8 := by decide +kernel

theorem honest_unbiased : Sampling.law xorCoins false = Sampling.law xorCoins true := by
  rw [Sampling.law_apply, Sampling.law_apply, honest_coin_counts, honest_coin_counts]

def output (xor abort : Bool) : Bool := if abort then false else xor
noncomputable def utility (penalty : ℝ) (xor abort : Bool) : ℝ :=
  (if output xor abort then 0 else 2) - (if abort then penalty else 0)

theorem reveal_optimal (penalty : ℝ) (hp : 2 ≤ penalty) (xor abort : Bool) :
    utility penalty xor abort ≤ utility penalty xor false := by
  cases xor <;> cases abort <;> simp [utility, output] <;> linarith

theorem reveal_strict (penalty : ℝ) (hp : 2 < penalty) (xor : Bool) :
    utility penalty xor true < utility penalty xor false := by
  cases xor <;> simp [utility, output] <;> linarith

theorem abort_bias (xor : Bool) : output xor xor = false := by cases xor <;> rfl

theorem weak_incentives_allow_bias : utility 2 true true = utility 2 true false := by
  norm_num [utility, output]

theorem no_penalty_profitable : utility 0 true false < utility 0 true true := by
  norm_num [utility, output]
end Dovetail.Examples.Beacon
