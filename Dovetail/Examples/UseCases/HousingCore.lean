import Dovetail.Mechanisms.Sealed

/-! Serial dictatorship allocates three indivisible houses to three residents
with strict rankings. Priority is publicly fixed, and every resident is enrolled:
abstention uses a fixed default ranking rather than opting out of housing. -/
namespace Dovetail.Examples.UseCases.Housing
open Mechanisms
abbrev Player := Fin 3
abbrev House := Fin 3
abbrev Preference := Fin 6
abbrev Reports := Player → Option Preference
abbrev Allocation := Player → House

def order (p : Preference) : Fin 3 → House :=
  (![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]] :
    Fin 6 → Fin 3 → House) p

def rank (p : Preference) (house : House) : Fin 3 :=
  if order p 0 = house then 0 else if order p 1 = house then 1 else 2

def pick (p : Preference) (taken : House → Bool) : House :=
  if !taken (order p 0) then order p 0 else
    if !taken (order p 1) then order p 1 else order p 2

def settle (r : Reports) : Allocation :=
  let first := order ((r 0).getD 0) 0
  let second := pick ((r 1).getD 0) (fun h => decide (h = first))
  let third := pick ((r 2).getD 0) (fun h => decide (h = first ∨ h = second))
  ![first, second, third]

def payoff (p : Preference) (house : House) : ℚ := 2 - (rank p house).val

abbrev mechanism : Sealed 3 :=
  ⟨Preference, Preference, Allocation, settle, fun values out i => payoff (values i) (out i),
    fun _ p => .submit p⟩

abbrev Feasible (out : Allocation) : Prop := ∀ i j, out i = out j → i = j

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem local_dominance : ∀ (p : Preference) (r : Reports) (i : Player) (d : Option Preference),
    payoff p (settle (Function.update r i d) i) ≤
      payoff p (settle (Function.update r i (some p)) i) := by
  intro p r i d
  fin_cases p <;> fin_cases i <;> revert r d <;> decide +kernel

theorem dominant : mechanism.Dominant := fun values r i d => local_dominance (values i) r i d

theorem feasible : ∀ r : Reports, Feasible (settle r) := by decide +kernel

/-- Any feasible weak Pareto improvement preserves every resident's utility. -/
theorem pareto_efficient : ∀ (values : Player → Preference) (alternative : Allocation),
    Feasible alternative →
    (∀ i, payoff (values i) (settle (fun j => some (values j)) i) ≤ payoff (values i) (alternative i)) →
    ∀ i, payoff (values i) (alternative i) = payoff (values i) (settle (fun j => some (values j)) i) := by
  decide +kernel

theorem payoff_bounded : ∀ (p : Preference) (house : House), |payoff p house| ≤ 2 := by decide +kernel

theorem priority_causes_envy :
    payoff 0 (settle (fun _ => some 0) 2) < payoff 0 (settle (fun _ => some 0) 0) := by decide +kernel
end Dovetail.Examples.UseCases.Housing
