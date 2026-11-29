import Dovetail.Optimization.FiniteMax

/-! Executable Clarke-pivot payments over an arbitrary fixed finite menu.
Valuations are arbitrary rational functions, including complementarities.
The range and its tie order must be fixed before receiving reports.
-/
namespace Dovetail.Mechanisms.Combinatorial
open scoped BigOperators
open Optimization
variable {n : ℕ} {Outcome : Type}
abbrev Reports (n : ℕ) (Outcome : Type) := Fin n → Outcome → ℚ

def allocate (M : Menu Outcome) (r : Reports n Outcome) : Outcome :=
  M.maximize (Groves.total (fun _ => 0) r)

def charge (M : Menu Outcome) (r : Reports n Outcome) (i : Fin n) : ℚ :=
  Groves.other (fun _ => 0) r i (M.maximize (Groves.other (fun _ => 0) r i)) -
    Groves.other (fun _ => 0) r i (allocate M r)

def payoff (M : Menu Outcome) (values reports : Reports n Outcome) (i : Fin n) : ℚ :=
  values i (allocate M reports) - charge M reports i

/-- The chosen allocation is one of the menu's candidates. -/
theorem feasible (M : Menu Outcome) (r : Reports n Outcome) : allocate M r ∈ M.candidates :=
  M.maximize_mem _

/-- The chosen allocation maximises the total reported value among the menu's candidates. -/
theorem efficient (M : Menu Outcome) (r : Reports n Outcome) (a : Outcome) (member : a ∈ M.candidates) :
    (∑ i, r i a) ≤ ∑ i, r i (allocate M r) := by
  simpa [Groves.total, allocate] using M.maximize_optimal (Groves.total (fun _ => 0) r) a member

/-- Reporting one's true values for every outcome is a dominant strategy: no alternative report
gives a bidder a higher payoff. -/
theorem dominant_truthful (M : Menu Outcome) (values reports : Reports n Outcome)
    (i : Fin n) (alternative : Outcome → ℚ) :
    payoff M values (Function.update reports i alternative) i ≤
      payoff M values (Function.update reports i (values i)) i := by
  let honest := Function.update reports i (values i)
  let deviant := Function.update reports i alternative
  have best := M.maximize_optimal (Groves.total (fun _ => 0) honest)
    (allocate M deviant) (feasible M deviant)
  change Groves.total (fun _ => 0) honest (allocate M deviant) ≤
    Groves.total (fun _ => 0) honest (allocate M honest) at best
  rw [Groves.split_total _ honest i, Groves.split_total _ honest i] at best
  have sameH := Groves.other_update (fun _ => 0) reports i (values i)
  have sameD := Groves.other_update (fun _ => 0) reports i alternative
  simp only [honest, Function.update_self, sameH] at best
  dsimp [payoff, charge]
  rw [sameD, sameH]
  dsimp [honest, deviant] at best
  linarith

/-- No bidder is paid: every charge is nonnegative. -/
theorem no_subsidy (M : Menu Outcome) (r : Reports n Outcome) (i : Fin n) : 0 ≤ charge M r i :=
  sub_nonneg.mpr (M.maximize_optimal _ _ (feasible M r))

/-- A truthful bidder whose values are nonnegative on every candidate outcome never ends with
negative payoff. -/
theorem individual_rationality (M : Menu Outcome) (values : Reports n Outcome) (i : Fin n)
    (nonnegative : ∀ a ∈ M.candidates, 0 ≤ values i a) : 0 ≤ payoff M values values i := by
  let outside := M.maximize (Groves.other (fun _ => 0) values i)
  have member : outside ∈ M.candidates := M.maximize_mem _
  have best := M.maximize_optimal (Groves.total (fun _ => 0) values) outside member
  change Groves.total (fun _ => 0) values outside ≤ Groves.total (fun _ => 0) values (allocate M values) at best
  rw [Groves.split_total _ values i, Groves.split_total _ values i] at best
  have own := nonnegative outside member
  dsimp [payoff, charge, outside] at *
  linarith

/-- Charge and IR bounds hold ex post against arbitrary other reports when the
participant reports truthfully and its own valuation is nonnegative. -/
theorem charge_le_value (M : Menu Outcome) (r : Reports n Outcome) (i : Fin n)
    (nonnegative : ∀ a ∈ M.candidates, 0 ≤ r i a) : charge M r i ≤ r i (allocate M r) := by
  have h := individual_rationality M r i nonnegative
  unfold payoff at h
  linarith

theorem nonnegative_revenue (M : Menu Outcome) (r : Reports n Outcome) : 0 ≤ ∑ i, charge M r i :=
  Finset.sum_nonneg (fun i _ => no_subsidy M r i)

/-- An accounting identity on derived balances. It does not check materialized
account updates or the execution of transfers. -/
theorem accounting_identity (M : Menu Outcome) (r : Reports n Outcome) (balances : Fin n → ℚ) :
    (∑ i, (balances i - charge M r i)) + (∑ i, charge M r i) = ∑ i, balances i := by
  rw [Finset.sum_sub_distrib]
  ring
end Dovetail.Mechanisms.Combinatorial
