import Dovetail.GameTheory
import Mathlib.Algebra.BigOperators.Fin

/-! # Audit (property 12): `CoalitionModel` is not tied to the game

**Review status: not checked by Angelo.**

`StrongNash`, `ParetoCoalitionResistant` and `TransferableCoalitionResistant` are
the standard notions over product deviations of the game. `CoalitionModel` instead
takes its `Deviation` type and `payoff` as free inputs; nothing requires the
deviations to include what coalitions can actually do, or the payoffs to agree
with the game.

Example: the prisoner's dilemma; both defecting is the recommended profile.

* `allDefect_not_strong`: the pair cooperating strictly gains, so it is not
  `StrongNash`.
* `rigged_no_member_gain`: with an empty deviation space, the strongest coalition
  property `NoMemberGain` holds, and with it `NoParetoGain` and `Transferable`.
* `product_detects`: a model whose deviations are the coalition's product
  strategies, paid by the game, rejects it.

By design, not a flaw: `side_payment_gap` shows a profile that is `StrongNash`
and Pareto-resistant, yet a coalition gains in total. With a side payment both
members gain; only `TransferableCoalitionResistant` catches it. -/

namespace DovetailAudit.Coalition
open Dovetail

/-! ## Prisoner's dilemma -/

/-- `true` cooperates. Both cooperate: 3 each. Both defect: 1 each.
    A lone defector gets 4, the lone cooperator 0. -/
def pd : StrategicGame (Fin 2) where
  Strategy _ := Bool
  payoff σ i :=
    match σ i, σ (1 - i) with
    | true, true => 3
    | false, false => 1
    | false, true => 4
    | true, false => 0

def allDefect : pd.Profile := fun _ => false
def allCooperate : pd.Profile := fun _ => true

theorem allDefect_not_strong : ¬ pd.StrongNash allDefect := by
  intro h
  refine h Finset.univ Finset.univ_nonempty allCooperate (fun i hi => (hi (Finset.mem_univ i)).elim) ?_
  intro i _
  fin_cases i <;> simp [pd, allDefect, allCooperate]

/-- A coalition model with no deviations at all. -/
def rigged : CoalitionModel pd := ⟨fun _ => Empty, fun _ _ d _ => d.elim⟩

theorem rigged_no_member_gain (k : ℕ) : rigged.NoMemberGain k allDefect :=
  fun _ _ d => d.elim

theorem rigged_transferable (k : ℕ) : rigged.Transferable k allDefect :=
  rigged.member_implies_transferable (rigged_no_member_gain k)

theorem rigged_no_pareto (k : ℕ) : rigged.NoParetoGain k allDefect :=
  rigged.member_implies_no_pareto (rigged_no_member_gain k)

/-- Deviations are the coalition's own strategies; outsiders keep the profile. -/
def product : CoalitionModel pd where
  Deviation _ := pd.Profile
  payoff σ C τ i := pd.payoff (fun j => if j ∈ C then τ j else σ j) i

theorem product_detects : ¬ product.NoAllStrictGain 2 allDefect := by
  intro h
  refine h Finset.univ Finset.univ_nonempty (by simp) allCooperate ?_
  intro i _
  fin_cases i <;> simp [product, pd, allDefect, allCooperate]

/-! ## By design: side payments -/

/-- Honest `(false, false)` pays 2 each. Joint `(true, true)` pays 1 and 5.
    Any lone switch pays 0 to both. -/
def bribe : StrategicGame (Fin 2) where
  Strategy _ := Bool
  payoff σ i :=
    match σ 0, σ 1 with
    | false, false => 2
    | true, true => if i = 0 then 1 else 5
    | _, _ => 0

def honest : bribe.Profile := fun _ => false

/-- Every profile, with its payoffs listed. -/
theorem bribe_cases (τ : bribe.Profile) :
    (τ 0 = false ∧ τ 1 = false) ∨ (τ 0 = true ∧ τ 1 = true) ∨
      (τ 0 = true ∧ τ 1 = false) ∨ (τ 0 = false ∧ τ 1 = true) := by
  cases h0 : τ 0 <;> cases h1 : τ 1 <;> simp

/-- A joint switch must include player 0, who loses by it. -/
theorem zero_mem {C : Finset (Fin 2)} {τ : bribe.Profile}
    (out : bribe.OutsideUnchanged C honest τ) (h0 : τ 0 = true) : (0 : Fin 2) ∈ C := by
  by_contra hC
  have := out 0 hC
  simp [honest, h0] at this

/-- Player 0 is worse off whenever `τ` is not the honest profile. -/
theorem zero_loses (τ : bribe.Profile) (h : ¬ (τ 0 = false ∧ τ 1 = false)) :
    bribe.payoff τ 0 < bribe.payoff honest 0 := by
  rcases bribe_cases τ with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact (h ⟨h0, h1⟩).elim
  all_goals simp [bribe, honest, h0, h1]

/-- Unless `τ` is honest, player 0 must have deviated, so `0 ∈ C`. -/
theorem zero_mem_of_change {C : Finset (Fin 2)} {τ : bribe.Profile}
    (out : bribe.OutsideUnchanged C honest τ) (h : ¬ (τ 0 = false ∧ τ 1 = false)) :
    (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C := by
  by_contra hC
  push_neg at hC
  exact h ⟨by simpa [honest] using out 0 hC.1, by simpa [honest] using out 1 hC.2⟩

theorem side_payment_gap :
    bribe.StrongNash honest ∧ bribe.ParetoCoalitionResistant honest ∧
      ¬ bribe.TransferableCoalitionResistant 2 honest := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC τ out hall
    by_cases hτ : τ 0 = false ∧ τ 1 = false
    · obtain ⟨i, hi⟩ := hC
      have := hall i hi
      have hτeq : τ = honest := by
        funext j; fin_cases j
        · simpa [honest] using hτ.1
        · simpa [honest] using hτ.2
      rw [hτeq] at this
      exact lt_irrefl _ this
    · rcases bribe_cases τ with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact hτ ⟨h0, h1⟩
      · exact absurd (hall 0 (zero_mem out h0)) (not_lt.mpr (zero_loses τ hτ).le)
      · exact absurd (hall 0 (zero_mem out h0)) (not_lt.mpr (zero_loses τ hτ).le)
      · rcases zero_mem_of_change out hτ with h | h
        · exact absurd (hall 0 h) (not_lt.mpr (zero_loses τ hτ).le)
        · have := hall 1 h
          simp [bribe, honest, h0, h1] at this
          norm_num at this
  · intro C τ out ⟨hweak, i, hi, hstrict⟩
    by_cases hτ : τ 0 = false ∧ τ 1 = false
    · have hτeq : τ = honest := by
        funext j; fin_cases j
        · simpa [honest] using hτ.1
        · simpa [honest] using hτ.2
      rw [hτeq] at hstrict
      exact lt_irrefl _ hstrict
    · rcases zero_mem_of_change out hτ with h | h
      · exact absurd (hweak 0 h) (not_le.mpr (zero_loses τ hτ))
      · rcases bribe_cases τ with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact hτ ⟨h0, h1⟩
        · exact absurd (hweak 0 (zero_mem out h0)) (not_le.mpr (zero_loses τ hτ))
        · exact absurd (hweak 0 (zero_mem out h0)) (not_le.mpr (zero_loses τ hτ))
        · have := hweak 1 h
          simp [bribe, honest, h0, h1] at this
          norm_num at this
  · intro h
    have := h Finset.univ (by simp) (fun _ => true) (fun i hi => (hi (Finset.mem_univ i)).elim)
    simp [bribe, honest, Fin.sum_univ_two] at this
    norm_num at this

end DovetailAudit.Coalition

#print axioms DovetailAudit.Coalition.allDefect_not_strong
#print axioms DovetailAudit.Coalition.rigged_no_member_gain
#print axioms DovetailAudit.Coalition.product_detects
#print axioms DovetailAudit.Coalition.side_payment_gap
