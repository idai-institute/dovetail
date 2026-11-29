import Dovetail.Mechanisms.Combinatorial.Allocation
import Dovetail.Mechanisms.Privacy

/-! The resource auction as a sealed operational protocol. Each bidder submits
a complete bounded bundle-valuation table; silence/abort/malformed input is zero.
The finite bound supports escrow and integrability for arbitrary randomized
private-memory attacks. Symbolic rational DSIC above has no magnitude bound. -/
namespace Dovetail.Mechanisms.Combinatorial
open scoped BigOperators
open Optimization
variable {n m bound : ℕ}

abbrev Bid (m bound : ℕ) := Finset (Fin m) → Fin (bound + 1)
abbrev Submitted (n m bound : ℕ) := Fin n → Option (Bid m bound)

def reported (r : Submitted n m bound) : Reports n (Assignment n m) :=
  fun i a => (((r i).getD (fun _ => 0)) (bundle a i)).val

theorem reported_nonnegative (r : Submitted n m bound) (i : Fin n) (a : Assignment n m) :
    0 ≤ reported r i a := by unfold reported; positivity

theorem reported_bounded (r : Submitted n m bound) (i : Fin n) (a : Assignment n m) :
    reported r i a ≤ bound := by
  have h := (((r i).getD (fun _ => 0)) (bundle a i)).isLt
  change (((((r i).getD (fun _ => 0)) (bundle a i)).val : ℚ)) ≤ (bound : ℚ)
  exact_mod_cast (show (((r i).getD (fun _ => 0)) (bundle a i)).val ≤ bound by omega)

structure Result (n m bound : ℕ) where
  assignment : Assignment n m
  payments : Fin n → ℚ
  nonnegative : ∀ i, 0 ≤ payments i
  bounded : ∀ i, payments i ≤ bound

def settle (M : Menu (Assignment n m)) (r : Submitted n m bound) : Result n m bound where
  assignment := allocate M (reported r)
  payments := charge M (reported r)
  nonnegative := no_subsidy M (reported r)
  bounded i := (charge_le_value M (reported r) i (fun a _ => reported_nonnegative r i a)).trans (reported_bounded r i _)

def valueReports (v : Fin n → Bid m bound) : Reports n (Assignment n m) :=
  reported (fun i => some (v i))

def outcomeUtility (v : Fin n → Bid m bound) (out : Result n m bound) (i : Fin n) : ℚ :=
  ((v i (bundle out.assignment i)).val : ℚ) - out.payments i

abbrev mechanism (M : Menu (Assignment n m)) (bound : ℕ) : Sealed n :=
  ⟨Bid m bound, Bid m bound, Result n m bound, settle M,
    outcomeUtility, fun _ v => .submit v⟩

theorem reported_update (r : Submitted n m bound) (i : Fin n) (alternative : Option (Bid m bound)) :
    reported (Function.update r i alternative) = Function.update (reported r) i
      (fun a => ((alternative.getD (fun _ => 0)) (bundle a i)).val) := by
  funext j a
  by_cases eq : j = i <;> simp [reported, Function.update_apply, eq]

/-- The combinatorial auction mechanism is dominant-strategy truthful for every menu and value
bound. -/
theorem dominant (M : Menu (Assignment n m)) (bound : ℕ) : (mechanism M bound).Dominant := by
  intro v r i alternative
  change payoff M (valueReports v) (reported (Function.update r i alternative)) i ≤
    payoff M (valueReports v) (reported (Function.update r i (some (v i)))) i
  rw [reported_update, reported_update]
  exact dominant_truthful M (valueReports v) (reported r) i _

/-- The combinatorial auction mechanism is individually rational for every menu and value bound. -/
theorem participation (M : Menu (Assignment n m)) (bound : ℕ) : (mechanism M bound).IndividuallyRational := by
  intro v i
  exact individual_rationality M (valueReports v) i (fun a _ => reported_nonnegative _ i a)

theorem utility_bounded (v : Fin n → Bid m bound) (out : Result n m bound) (i : Fin n) :
    |(outcomeUtility v out i : ℝ)| ≤ bound := by
  have hn := out.nonnegative i
  have hb := out.bounded i
  have hv : (v i (bundle out.assignment i)).val ≤ bound := by
    have := (v i (bundle out.assignment i)).isLt
    omega
  have hq : |outcomeUtility v out i| ≤ (bound : ℚ) := by
    unfold outcomeUtility
    have hvq : ((v i (bundle out.assignment i)).val : ℚ) ≤ bound := by exact_mod_cast hv
    have h0 : (0 : ℚ) ≤ (v i (bundle out.assignment i)).val := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast hq

noncomputable def setup (M : Menu (Assignment n m)) (bound : ℕ) : (mechanism M bound).Setup where
  prior := PMF.pure (fun _ _ => 0)
  bound := bound
  bound_nonnegative := by positivity
  utility_bounded := utility_bounded
  substrate := "Authenticated private one-shot bundle-table admission; report-independent public allocation menu; exact verified exhaustive optimizer; Clarke-pivot transfers on an atomic ledger; each bidder escrows the public valuation bound; quasilinear utility without fees or externalities; two enabled rounds. No coalition-proofness or computational efficiency claim."

theorem arbitrary_memory_incentive (M : Menu (Assignment n m)) (bound : ℕ) :
    (setup M bound).MemoryIncentive := (setup M bound).memory_incentive (dominant M bound)

/-- Escrow is fully accounted for: refunds and payments add up to the deposits, `n * bound`. -/
theorem escrow_accounting_identity (M : Menu (Assignment n m)) (r : Submitted n m bound) :
    (∑ i, ((bound : ℚ) - (settle M r).payments i)) +
      (∑ i, (settle M r).payments i) = n * (bound : ℚ) := by
  simpa using accounting_identity M (reported r) (fun _ => (bound : ℚ))

/-- No payment exceeds a bidder's deposit, the value bound. -/
theorem solvent (M : Menu (Assignment n m)) (r : Submitted n m bound) (i : Fin n) :
    0 ≤ (bound : ℚ) - (settle M r).payments i := sub_nonneg.mpr ((settle M r).bounded i)
end Dovetail.Mechanisms.Combinatorial
