import Dovetail.Mechanisms.Sealed

/-! # Audit (property 13): the outside option is an input, not an outside

**Review status: not checked by Angelo.**

Every IR predicate compares a payoff with an outside option that is supplied by
the caller (or hardcoded to `0`). Nothing ties it to an available abstention or
to the value of an alternative opportunity.

* **`StrategicGame.IndividuallyRational outside`** accepts any `outside`.
  `ir_of_own_payoff`: with the profile's own payoffs as outside option, every
  profile of every game is IR. `ir_payoff_invariant`: IR only sees payoffs.
* **Opportunity cost is inexpressible.** `outside : Player → ℝ` is a constant.
  `no_constant_outside`: when the alternative pays more exactly if the other
  player joins, no constant outside option makes IR mean "joining beats the
  alternative" at every profile.
* **`Sealed.IndividuallyRational`** compares with a literal `0`, but abstention
  is a report the mechanism still settles. `sealed_ir` holds for a mechanism that
  pays abstainers 1, while `sealed_abstaining_better` shows abstaining wins. -/

namespace DovetailAudit.Participation
open Dovetail Dovetail.Mechanisms

/-! ## `StrategicGame.IndividuallyRational` accepts any outside option -/

/-- With the profile's own payoffs as outside option, every profile is IR. -/
theorem ir_of_own_payoff {Player : Type} (G : StrategicGame Player) (σ : G.Profile) :
    G.IndividuallyRational (fun i => G.payoff σ i) σ :=
  fun _ => le_rfl

/-- IR compares each payoff with a constant, so it cannot tell apart profiles
at which every player's payoff is the same. -/
theorem ir_payoff_invariant {Player : Type} (G : StrategicGame Player)
    (outside : Player → ℝ) {σ τ : G.Profile} (same : ∀ i, G.payoff σ i = G.payoff τ i) :
    G.IndividuallyRational outside σ ↔ G.IndividuallyRational outside τ := by
  simp only [StrategicGame.IndividuallyRational, same]

/-! ## Opportunity costs that depend on others cannot be encoded -/

/-- Two players; `true` = join the project. Joining pays 1 whatever happens. -/
abbrev joinGame : StrategicGame (Fin 2) where
  Strategy := fun _ => Bool
  payoff := fun _ _ => 1

/-- The alternative use of i's resources pays 2 when the other player joins
(it is then uncrowded) and 0 otherwise. -/
def alternative (σ : joinGame.Profile) (i : Fin 2) : ℝ :=
  if (σ (1 - i) : Bool) = true then 2 else 0

/-- Joining is rational iff it beats the alternative at that profile. -/
def OpportunityIR (σ : joinGame.Profile) : Prop :=
  ∀ i, alternative σ i ≤ joinGame.payoff σ i

theorem no_constant_outside :
    ¬ ∃ outside : Fin 2 → ℝ, ∀ σ : joinGame.Profile,
      joinGame.IndividuallyRational outside σ ↔ OpportunityIR σ := by
  rintro ⟨outside, h⟩
  have alone : OpportunityIR (fun _ => false) := by
    intro i
    unfold alternative
    rw [if_neg Bool.false_ne_true]
    norm_num
  have crowded : ¬ OpportunityIR (fun _ => true) := by
    intro hc
    have := hc 0
    norm_num [alternative] at this
  have same := ir_payoff_invariant joinGame outside
    (σ := fun _ => false) (τ := fun _ => true) (fun _ => rfl)
  exact crowded ((h _).mp (same.mp ((h _).mpr alone)))

/-! ## `Sealed.IndividuallyRational` uses a literal `0`, not abstention -/

/-- One player. A missing report (abstain, abort, malformed or silence) is paid
1; a submitted report is paid 0. -/
def payAbstainers : Sealed 1 where
  Private := Unit
  Report := Unit
  Outcome := Option Unit
  settle r := r 0
  utility _ o _ := if o = none then 1 else 0
  recommend _ _ := .submit ()

theorem sealed_ir : payAbstainers.IndividuallyRational := by
  intro values i
  simp [Sealed.reportUtility, Sealed.honestReports, payAbstainers, decode]

theorem sealed_abstaining_better (values : Fin 1 → Unit) :
    payAbstainers.reportUtility values (payAbstainers.honestReports values) 0 <
      payAbstainers.reportUtility values
        (Function.update (payAbstainers.honestReports values) 0 none) 0 := by
  simp [Sealed.reportUtility, Sealed.honestReports, payAbstainers, decode]

/-- Abstention is a physical action of the operational arena. -/
theorem sealed_abstain_is_missing_report :
    decode (Message.abstain : Message payAbstainers.Report) = none := rfl

end DovetailAudit.Participation

#print axioms DovetailAudit.Participation.ir_of_own_payoff
#print axioms DovetailAudit.Participation.ir_payoff_invariant
#print axioms DovetailAudit.Participation.no_constant_outside
#print axioms DovetailAudit.Participation.sealed_ir
#print axioms DovetailAudit.Participation.sealed_abstaining_better
#print axioms DovetailAudit.Participation.sealed_abstain_is_missing_report
