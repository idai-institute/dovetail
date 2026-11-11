import Dovetail.Mechanisms.Sealed
import Mathlib.Data.Finset.Max

/-! Symbolic Groves/Clarke allocation over any nonempty finite outcome space and
any finite participant count. Rational valuations have no fixed magnitude bound.
Public costs are part of the objective. Feasibility is encoded by the outcome type;
this does not supply a solver for an infinite outcome space or a physical allocation. -/
noncomputable section
namespace Dovetail.Mechanisms.Groves
open scoped BigOperators Classical
variable {n : ℕ} {Outcome : Type} [Fintype Outcome] [Nonempty Outcome]
abbrev Reports (n : ℕ) (Outcome : Type) := Fin n → Outcome → ℚ

def total («public» : Outcome → ℚ) (reports : Reports n Outcome) (outcome : Outcome) : ℚ :=
  «public» outcome + ∑ i, reports i outcome

def other («public» : Outcome → ℚ) (reports : Reports n Outcome) (i : Fin n) (outcome : Outcome) : ℚ :=
  «public» outcome + ∑ j ∈ Finset.univ.erase i, reports j outcome

omit [Fintype Outcome] [Nonempty Outcome] in
theorem split_total («public» : Outcome → ℚ) (reports : Reports n Outcome) (i : Fin n) (outcome : Outcome) :
    total «public» reports outcome = reports i outcome + other «public» reports i outcome := by
  have h := Finset.sum_erase_add Finset.univ (fun j => reports j outcome) (Finset.mem_univ i)
  dsimp [total, other]
  linarith

def maximize (score : Outcome → ℚ) : Outcome :=
  Classical.choose (Finset.exists_max_image Finset.univ score Finset.univ_nonempty)

theorem maximize_optimal (score : Outcome → ℚ) (alternative : Outcome) :
    score alternative ≤ score (maximize score) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ score Finset.univ_nonempty)).2 alternative (Finset.mem_univ _)

def allocate («public» : Outcome → ℚ) (reports : Reports n Outcome) : Outcome := maximize (total «public» reports)
def charge («public» : Outcome → ℚ) (reports : Reports n Outcome) (i : Fin n) : ℚ :=
  other «public» reports i (maximize (other «public» reports i)) - other «public» reports i (allocate «public» reports)
def payoff («public» : Outcome → ℚ) (values reports : Reports n Outcome) (i : Fin n) : ℚ :=
  values i (allocate «public» reports) - charge «public» reports i

omit [Fintype Outcome] [Nonempty Outcome] in
theorem other_update («public» : Outcome → ℚ) (reports : Reports n Outcome) (i : Fin n) (report : Outcome → ℚ) :
    other «public» (Function.update reports i report) i = other «public» reports i := by
  funext outcome
  simp only [other]
  congr 1
  apply Finset.sum_congr rfl
  intro j member
  simp [Function.update_of_ne (Finset.mem_erase.mp member).1]

theorem dominant_truthful («public» : Outcome → ℚ) (values reports : Reports n Outcome)
    (i : Fin n) (alternative : Outcome → ℚ) :
    payoff «public» values (Function.update reports i alternative) i ≤
      payoff «public» values (Function.update reports i (values i)) i := by
  let honest := Function.update reports i (values i)
  let deviant := Function.update reports i alternative
  have best := maximize_optimal (total «public» honest) (allocate «public» deviant)
  change total «public» honest (allocate «public» deviant) ≤ total «public» honest (allocate «public» honest) at best
  rw [split_total «public» honest i, split_total «public» honest i] at best
  have sameH := other_update «public» reports i (values i)
  have sameD := other_update «public» reports i alternative
  simp only [honest, Function.update_self, sameH] at best
  dsimp [payoff, charge]
  rw [sameD, sameH]
  dsimp [honest, deviant] at best
  linarith

theorem nonnegative_charge («public» : Outcome → ℚ) (reports : Reports n Outcome) (i : Fin n) :
    0 ≤ charge «public» reports i := sub_nonneg.mpr (maximize_optimal _ _)

theorem individually_rational («public» : Outcome → ℚ) (values : Reports n Outcome)
    (i : Fin n) (nonnegative : ∀ outcome, 0 ≤ values i outcome) : 0 ≤ payoff «public» values values i := by
  let outside := maximize (other «public» values i)
  have best := maximize_optimal (total «public» values) outside
  change total «public» values outside ≤ total «public» values (allocate «public» values) at best
  rw [split_total «public» values i, split_total «public» values i] at best
  have own := nonnegative outside
  dsimp [payoff, charge, outside] at *
  linarith
end Dovetail.Mechanisms.Groves
