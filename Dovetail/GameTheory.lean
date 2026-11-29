import Dovetail.Prelude

noncomputable section
namespace Dovetail
open scoped BigOperators
open scoped Classical

/-- A payoff game. Strategy types may contain programs, behavioral controllers,
    randomized policies, or only the deviations admitted by a computational model. -/
structure StrategicGame (Player : Type) where
  Strategy : Player → Type
  payoff : ((i : Player) → Strategy i) → Player → ℝ

namespace StrategicGame
variable {Player : Type} (G : StrategicGame Player)
abbrev Profile := (i : Player) → G.Strategy i
def change (σ : G.Profile) (i : Player) (τ : G.Strategy i) : G.Profile :=
  Function.update σ i τ

def EpsilonNash (ε : ℝ) (σ : G.Profile) : Prop :=
  0 ≤ ε ∧ ∀ i τ, G.payoff (G.change σ i τ) i ≤ G.payoff σ i + ε
def Nash (σ : G.Profile) : Prop :=
  ∀ i τ, G.payoff (G.change σ i τ) i ≤ G.payoff σ i
def Dominant (i : Player) (s : G.Strategy i) : Prop :=
  ∀ σ τ, G.payoff (G.change σ i τ) i ≤ G.payoff (G.change σ i s) i
def DominantProfile (σ : G.Profile) : Prop := ∀ i, G.Dominant i (σ i)
def IndividuallyRational (outside : Player → ℝ) (σ : G.Profile) : Prop :=
  ∀ i, outside i ≤ G.payoff σ i

theorem change_self (σ : G.Profile) (i : Player) : G.change σ i (σ i) = σ :=
  Function.update_eq_self i σ

theorem dominant_nash {σ : G.Profile} (h : G.DominantProfile σ) : G.Nash σ := by
  intro i τ
  simpa only [G.change_self] using h i σ τ
theorem nash_epsilon {σ : G.Profile} (h : G.Nash σ) {ε : ℝ} (he : 0 ≤ ε) :
    G.EpsilonNash ε σ := by
  exact ⟨he, fun i τ => (h i τ).trans (le_add_of_nonneg_right he)⟩

/-- IR follows from IC only when abstention is an available deviation yielding
    at least the specified outside option at the evaluated participation stage. -/
theorem nash_ir {σ : G.Profile} (h : G.Nash σ)
    (abstain : (i : Player) → G.Strategy i) (outside : Player → ℝ)
    (hout : ∀ i, outside i ≤ G.payoff (G.change σ i (abstain i)) i) :
    G.IndividuallyRational outside σ := fun i => (hout i).trans (h i (abstain i))

def OutsideUnchanged (C : Finset Player) (σ τ : G.Profile) : Prop :=
  ∀ i, i ∉ C → τ i = σ i

/-- Product-profile coalitions. For pooled information and correlated moves,
    use `CoalitionModel` below instead of silently granting these capabilities. -/
def StrongNash (σ : G.Profile) : Prop :=
  ∀ C : Finset Player, C.Nonempty → ∀ τ, G.OutsideUnchanged C σ τ →
    ¬ (∀ i ∈ C, G.payoff σ i < G.payoff τ i)
def ParetoCoalitionResistant (σ : G.Profile) : Prop :=
  ∀ C : Finset Player, ∀ τ, G.OutsideUnchanged C σ τ →
    ¬ ((∀ i ∈ C, G.payoff σ i ≤ G.payoff τ i) ∧
      ∃ i ∈ C, G.payoff σ i < G.payoff τ i)
def TransferableCoalitionResistant (k : ℕ) (σ : G.Profile) : Prop :=
  ∀ C : Finset Player, C.card ≤ k → ∀ τ, G.OutsideUnchanged C σ τ →
    (∑ i ∈ C, G.payoff τ i) ≤ ∑ i ∈ C, G.payoff σ i

/-- Sum of the players' payoffs. This is social welfare only when every party
    whose surplus counts is a `Player` of `G` and payoffs share one transferable
    unit. If payoffs are net of transfers to a party outside the player set (a
    seller, a treasury, a fee sink), this sum records each transfer as a loss.
    State such objectives with `WelfareWith` or `EfficientFor` instead. -/
def Welfare [Fintype Player] (σ : G.Profile) : ℝ := ∑ i, G.payoff σ i

/-- Optimality of `σ` among `feasible` profiles for an explicitly supplied
    objective. The objective is part of the claim: allocative value, total
    surplus including non-player recipients, or any other outcome-level measure. -/
def EfficientFor (welfare : G.Profile → ℝ) (feasible : Set G.Profile) (σ : G.Profile) : Prop :=
  σ ∈ feasible ∧ ∀ τ ∈ feasible, welfare τ ≤ welfare σ

/-- Player payoffs plus the surplus `external` of parties outside the player set,
    for example the revenue received by a non-strategic seller. -/
def WelfareWith [Fintype Player] (external : G.Profile → ℝ) (σ : G.Profile) : ℝ :=
  G.Welfare σ + external σ

/-- Optimality for the sum of player payoffs alone. This is an efficiency claim
    only under the closed-economy reading documented at `Welfare`. With payments
    to a non-player it prefers profiles that lower those payments, even when the
    allocation is unchanged (`Examples.Vickrey.payoff_sum_prefers_low_bids`). -/
def Efficient [Fintype Player] (feasible : Set G.Profile) (σ : G.Profile) : Prop :=
  G.EfficientFor G.Welfare feasible σ

/-- Payoff-sum efficiency means feasibility and maximal player-payoff sum over the feasible set. -/
theorem efficient_iff [Fintype Player] (feasible : Set G.Profile) (σ : G.Profile) :
    G.Efficient feasible σ ↔ σ ∈ feasible ∧ ∀ τ ∈ feasible, G.Welfare τ ≤ G.Welfare σ :=
  Iff.rfl

/-- Efficiency depends on the objective only through its values. -/
theorem efficientFor_congr {welfare welfare' : G.Profile → ℝ}
    (same : ∀ σ, welfare σ = welfare' σ) (feasible : Set G.Profile) (σ : G.Profile) :
    G.EfficientFor welfare feasible σ ↔ G.EfficientFor welfare' feasible σ := by
  obtain rfl : welfare = welfare' := funext same
  exact Iff.rfl

/-- If outside surplus is constant on the feasible set, payoff-sum efficiency
    and efficiency for total surplus agree. This is the closed-economy case. -/
theorem efficient_iff_efficientFor_welfareWith [Fintype Player]
    (external : G.Profile → ℝ) (feasible : Set G.Profile) (σ : G.Profile) (c : ℝ)
    (fixed : ∀ τ ∈ feasible, external τ = c) :
    G.Efficient feasible σ ↔ G.EfficientFor (G.WelfareWith external) feasible σ := by
  constructor
  · rintro ⟨member, best⟩
    refine ⟨member, fun τ hτ => ?_⟩
    have bound := best τ hτ
    have eτ := fixed τ hτ
    have eσ := fixed σ member
    unfold WelfareWith
    linarith
  · rintro ⟨member, best⟩
    refine ⟨member, fun τ hτ => ?_⟩
    have bound := best τ hτ
    have eτ := fixed τ hτ
    have eσ := fixed σ member
    unfold WelfareWith at bound
    linarith

end StrategicGame

/-- Explicit deviation interface, allowing centralized, correlated coalition policies.
    `payoff` must be instantiated from their actual execution law. No feasibility
    or information restriction is supplied automatically by this interface. -/
structure CoalitionModel {Player : Type} (G : StrategicGame Player) where
  Deviation : Finset Player → Type
  payoff : G.Profile → (C : Finset Player) → Deviation C → Player → ℝ

namespace CoalitionModel
variable {Player : Type} {G : StrategicGame Player} (M : CoalitionModel G)
def NoAllStrictGain (k : ℕ) (σ : G.Profile) : Prop :=
  ∀ C, C.Nonempty → C.card ≤ k → ∀ d : M.Deviation C,
    ¬ (∀ i ∈ C, G.payoff σ i < M.payoff σ C d i)
def NoParetoGain (k : ℕ) (σ : G.Profile) : Prop :=
  ∀ C, C.card ≤ k → ∀ d : M.Deviation C,
    ¬ ((∀ i ∈ C, G.payoff σ i ≤ M.payoff σ C d i) ∧
      ∃ i ∈ C, G.payoff σ i < M.payoff σ C d i)
def NoMemberGain (k : ℕ) (σ : G.Profile) : Prop :=
  ∀ C, C.card ≤ k → ∀ d : M.Deviation C, ∀ i ∈ C,
    M.payoff σ C d i ≤ G.payoff σ i
def Transferable (k : ℕ) (σ : G.Profile) : Prop :=
  ∀ C, C.card ≤ k → ∀ d : M.Deviation C,
    (∑ i ∈ C, M.payoff σ C d i) ≤ ∑ i ∈ C, G.payoff σ i

theorem member_implies_transferable {k : ℕ} {σ : G.Profile}
    (h : M.NoMemberGain k σ) : M.Transferable k σ := by
  intro C hC d
  exact Finset.sum_le_sum (fun i hi => h C hC d i hi)
theorem member_implies_no_pareto {k : ℕ} {σ : G.Profile}
    (h : M.NoMemberGain k σ) : M.NoParetoGain k σ := by
  intro C hC d hp
  obtain ⟨i, hi, hgain⟩ := hp.2
  exact (not_lt_of_ge (h C hC d i hi)) hgain
end CoalitionModel

/-- Utilities at every private-type profile; interim expectations are supplied
    separately, so ex-post and Bayesian IC cannot be conflated. -/
structure BayesianGame (Player : Type) where
  PrivateType : Player → Type
  Strategy : Player → Type
  payoff : ((i : Player) → PrivateType i) → ((i : Player) → Strategy i) → Player → ℝ

namespace BayesianGame
variable {Player : Type} (B : BayesianGame Player)
abbrev Policy := (i : Player) → B.PrivateType i → B.Strategy i
def atType (σ : B.Policy) (θ : (i : Player) → B.PrivateType i) := fun i => σ i (θ i)
def ExPostIC (σ : B.Policy) : Prop :=
  ∀ θ i τ, B.payoff θ (Function.update (B.atType σ θ) i τ) i ≤ B.payoff θ (B.atType σ θ) i
/-- `interim i t σ` must be constructed by conditioning a declared common prior
    on the player's positive-probability type, or from explicitly declared beliefs. -/
def InterimIncentiveInequality (interim : (i : Player) → B.PrivateType i → B.Policy → ℝ)
    (supported : (i : Player) → B.PrivateType i → Prop) (σ : B.Policy) : Prop :=
  ∀ i t, supported i t → ∀ τ : B.PrivateType i → B.Strategy i,
    interim i t (Function.update σ i τ) ≤ interim i t σ
def InterimParticipationInequality (interim : (i : Player) → B.PrivateType i → B.Policy → ℝ)
    (outside : (i : Player) → B.PrivateType i → ℝ)
    (supported : (i : Player) → B.PrivateType i → Prop) (σ : B.Policy) : Prop :=
  ∀ i t, supported i t → outside i t ≤ interim i t σ
end BayesianGame

/-- A family of Nash inequalities. This algebraic helper does not establish
    that the supplied games are subgames of one protocol. For a public-state
    operational definition use `RankedGame.SubgamePerfect`. -/
def ContinuationNash {Player History : Type} (G : StrategicGame Player)
    (continuation : History → StrategicGame Player)
    (restrict : (h : History) → G.Profile → (continuation h).Profile)
    (σ : G.Profile) : Prop := ∀ h, (continuation h).Nash (restrict h σ)

def BudgetBalanced {Player Outcome : Type} [Fintype Player]
    (payment : Outcome → Player → ℝ) (cost : Outcome → ℝ) (o : Outcome) : Prop :=
  (∑ i, payment o i) = cost o
def NoDeficit {Player Outcome : Type} [Fintype Player]
    (payment : Outcome → Player → ℝ) (cost : Outcome → ℝ) (o : Outcome) : Prop :=
  cost o ≤ ∑ i, payment o i

/-- Relative algebraic bound over caller-supplied games and deviation payoffs.
    This is not an operational (k,t)-resilience property: a use must separately
    derive those games from executions with Byzantine and rational actors. -/
def Schemas.KTIncentiveBound {Player : Type} (k t : ℕ)
    (ByzantineBehavior : Finset Player → Type)
    (G : (B : Finset Player) → ByzantineBehavior B → StrategicGame Player)
    (M : (B : Finset Player) → (b : ByzantineBehavior B) → CoalitionModel (G B b))
    (honest : (B : Finset Player) → (b : ByzantineBehavior B) → (G B b).Profile) : Prop :=
  ∀ B, B.card ≤ t → ∀ b C, Disjoint B C → C.card ≤ k →
    ∀ d : (M B b).Deviation C, ∀ i ∈ C,
      (M B b).payoff (honest B b) C d i ≤ (G B b).payoff (honest B b) i

end Dovetail
