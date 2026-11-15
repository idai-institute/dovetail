import Dovetail.GameTheory

/-! Representation obligations for coalition security. A no-gain theorem over
an over-approximation transfers through memberwise payoff upper bounds. Equality
is the stronger obligation for a faithful payoff simulation; nonempty deviation
spaces alone are not coverage. -/
noncomputable section
open scoped Classical
namespace Dovetail.CoalitionModel
variable {Player : Type} {G : StrategicGame Player}

/-- Every intended deviation is represented by one abstract deviation that
upper-bounds all coalition members together, at the same baseline profile. -/
def Covers (wide precise : CoalitionModel G) : Prop :=
  ∀ σ C (d : precise.Deviation C), ∃ e : wide.Deviation C,
    ∀ i ∈ C, precise.payoff σ C d i ≤ wide.payoff σ C e i

def FaithfullyRepresents (wide precise : CoalitionModel G) : Prop :=
  ∀ σ C (d : precise.Deviation C), ∃ e : wide.Deviation C,
    ∀ i ∈ C, precise.payoff σ C d i = wide.payoff σ C e i

theorem FaithfullyRepresents.covers {wide precise : CoalitionModel G}
    (h : wide.FaithfullyRepresents precise) : wide.Covers precise := by
  intro σ C d
  obtain ⟨e, he⟩ := h σ C d
  exact ⟨e, fun i hi => le_of_eq (he i hi)⟩

theorem Covers.noMemberGain {wide precise : CoalitionModel G}
    (h : wide.Covers precise) {σ : G.Profile} {k : ℕ}
    (safe : wide.NoMemberGain k σ) : precise.NoMemberGain k σ := by
  intro C size d i member
  obtain ⟨e, bound⟩ := h σ C d
  exact (bound i member).trans (safe C size e i member)

theorem Covers.transferable {wide precise : CoalitionModel G}
    (h : wide.Covers precise) {σ : G.Profile} {k : ℕ}
    (safe : wide.Transferable k σ) : precise.Transferable k σ := by
  intro C size d
  obtain ⟨e, bound⟩ := h σ C d
  exact (Finset.sum_le_sum bound).trans (safe C size e)

/-- Ordinary pure product deviations restrict changes to coalition members.
This model does not silently add information pooling or shared randomness. -/
def product (G : StrategicGame Player) : CoalitionModel G where
  Deviation _ := G.Profile
  payoff σ C τ i := G.payoff (fun j => if j ∈ C then τ j else σ j) i
end Dovetail.CoalitionModel
