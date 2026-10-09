import Dovetail.GameTheory

/-! # Audit (property 10): `ExPostIC` is not dominant-strategy truthfulness

**Review status: not checked by Angelo.**

```
ExPostIC σ := ∀ θ i τ, payoff θ (update (atType σ θ) i τ) i ≤ payoff θ (atType σ θ) i
```
is correct ex-post incentive compatibility: truth is optimal **if everyone else
also follows `σ`**. `docs/DOVETAIL_AUDIT.md` lists it under dominant-strategy IC,
but it is weaker. Example: a mechanism that pays a player 1 when its honesty
matches the other player's (both truthful or both lying), and 0 otherwise.

* `truthful_ex_post`: the truthful policy is ex-post IC.
* `truthful_not_dominant`: if the other player lies, lying pays 1 and
  truth-telling pays 0. -/

namespace DovetailAudit.ExPostIC
open Dovetail

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- Types and reports are bits. Payoff 1 iff `i`'s honesty matches the other's. -/
def matchHonesty : BayesianGame (Fin 2) where
  PrivateType _ := Bool
  Strategy _ := Bool
  payoff θ r i := if (r i == θ i) == (r (other i) == θ (other i)) then 1 else 0

def truthful : matchHonesty.Policy := fun _ t => t

theorem truthful_ex_post : matchHonesty.ExPostIC truthful := by
  intro θ i τ
  fin_cases i <;> cases h0 : θ 0 <;> cases h1 : θ 1 <;> cases τ <;>
    simp [matchHonesty, BayesianGame.atType, truthful, other, Function.update, h0, h1]

/-- Dominant-strategy truthfulness: truth is optimal against **every** report of the others. -/
def DominantTruth (B : BayesianGame (Fin 2)) (σ : B.Policy) : Prop :=
  ∀ θ (r : (i : Fin 2) → B.Strategy i) i τ,
    B.payoff θ (Function.update r i τ) i ≤ B.payoff θ (Function.update r i (σ i (θ i))) i

theorem truthful_not_dominant : ¬ DominantTruth matchHonesty truthful := by
  intro h
  -- both types `true`; the other player reports `false` (lies); player 0 lies too
  have := h (fun _ => true) (fun _ => false) 0 false
  simp [matchHonesty, truthful, other, Function.update] at this
  norm_num at this

end DovetailAudit.ExPostIC

#print axioms DovetailAudit.ExPostIC.truthful_ex_post
#print axioms DovetailAudit.ExPostIC.truthful_not_dominant
