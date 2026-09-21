import Dovetail.Mechanisms.CostSharing.Coalitions
import Dovetail.Mechanisms.CostSharing.Resources
import Dovetail.Mechanisms.CoalitionResistance
import Dovetail.Mechanisms.Privacy

/-! Sealed, funded cost sharing with actual participant programs and centralized
coalition controllers. An absent/aborted/malformed bid means -1, so even a free
service cannot enroll someone who opted out. Public bounded reports support
escrow; the symbolic coalition theorem itself has no valuation magnitude bound. -/
namespace Dovetail.Mechanisms.CostSharing
open scoped BigOperators
variable {n bound : ℕ}

abbrev Bid (bound : ℕ) := Fin (bound + 1)
abbrev Submitted (n bound : ℕ) := Fin n → Option (Bid bound)

def reported (r : Submitted n bound) : Values n := fun i =>
  (r i).elim (-1) (fun b => (b.val : ℚ))

def valueProfile (v : Fin n → Bid bound) : Values n := fun i => (v i).val

namespace Rule
variable (R : Rule n)

def mechanism (bound : ℕ) : Sealed n :=
  ⟨Bid bound, Bid bound, Participants n, fun r => R.choose (reported r),
    fun v out => R.utility (valueProfile v) out, fun _ v => .submit v⟩

def standaloneTotal : ℚ := ∑ i, R.share {i} i

theorem standaloneTotal_nonnegative : 0 ≤ R.standaloneTotal :=
  Finset.sum_nonneg (fun i _ => R.nonnegative {i} i)

theorem share_le_standaloneTotal (S : Participants n) (i : Fin n) (member : i ∈ S) :
    R.share S i ≤ R.standaloneTotal := by
  calc
    _ ≤ R.share {i} i := R.cross {i} S (Finset.singleton_subset_iff.mpr member) i (by simp)
    _ ≤ _ := Finset.single_le_sum (fun j _ => R.nonnegative {j} j) (Finset.mem_univ i)

theorem utility_bounded (v : Fin n → Bid bound) (S : Participants n) (i : Fin n) :
    |(R.utility (valueProfile v) S i : ℝ)| ≤ (bound : ℝ) + R.standaloneTotal := by
  have nonnegative := R.standaloneTotal_nonnegative
  have result : |R.utility (valueProfile v) S i| ≤ (bound : ℚ) + R.standaloneTotal := by
    by_cases member : i ∈ S
    · have hn := R.nonnegative S i
      have hp := R.share_le_standaloneTotal S i member
      have hv : valueProfile v i ≤ (bound : ℚ) := by
        have h := (v i).isLt
        unfold valueProfile
        exact_mod_cast (show (v i).val ≤ bound by omega)
      have hv0 : 0 ≤ valueProfile v i := by unfold valueProfile; positivity
      simp only [utility, if_pos member]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [utility, if_neg member, abs_zero]
      positivity
  exact_mod_cast result

noncomputable def setup (bound : ℕ) : (R.mechanism bound).Setup where
  prior := PMF.pure (fun _ => (0 : Bid bound))
  bound := (bound : ℝ) + R.standaloneTotal
  bound_nonnegative := add_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr R.standaloneTotal_nonnegative)
  utility_bounded := R.utility_bounded
  substrate := "Fixed authenticated identities and public cost shares; private single-parameter values for excludable service, without fees, externalities or side transfers. Binding sealed admission followed by two-round enabled atomic settlement, truthful outsiders, escrow equal to the public report bound. Correlated private-memory coalition deviations are included; sybil identities and dishonest public resource requirements are not."

theorem reported_update (r : Submitted n bound) (i : Fin n) (d : Option (Bid bound)) :
    reported (Function.update r i d) = Function.update (reported r) i (d.elim (-1) (fun b => (b.val : ℚ))) := by
  funext j
  by_cases eq : j = i <;> simp [reported, Function.update_apply, eq]

theorem dominant (bound : ℕ) : (R.mechanism bound).Dominant := by
  intro v r i d
  change R.utility (valueProfile v) (R.choose (reported (Function.update r i d))) i ≤
    R.utility (valueProfile v) (R.choose (reported (Function.update r i (some (v i))))) i
  rw [reported_update, reported_update]
  exact R.strategyproof (valueProfile v) (reported r) i _

theorem participation (bound : ℕ) : (R.mechanism bound).IndividuallyRational :=
  fun v i => R.individually_rational (valueProfile v) i

theorem expected_report_coalitions (bound : ℕ) : (R.mechanism bound).ExpectedReportCoalitionResistance := by
  intro v C X p reports outsiders integrable no_harm
  apply R.expected_group_strategyproof (valueProfile v) C p (fun x => R.choose (reported (reports x)))
    _ integrable no_harm
  intro x possible i member outside
  have admitted := R.choose_affordable (reported (reports x)) i member
  have honest : reports x i = some (v i) := outsiders x possible i outside
  simpa [reported, honest, valueProfile] using admitted

/-- Expected utility of actual correlated, private-memory coalition execution;
all coalition sizes, all private profiles, all controller memory types. -/
theorem arbitrary_memory_coalitions (bound : ℕ) : (R.setup bound).ExpectedCoalitionResistance :=
  (R.setup bound).expected_coalition_of_reports (R.expected_report_coalitions bound)

theorem abstention_excluded (r : Submitted n bound) (i : Fin n) (absent : r i = none) :
    i ∉ R.choose (reported r) := by
  intro member
  have h := R.choose_affordable (reported r) i member
  have nonnegative := R.nonnegative (R.choose (reported r)) i
  simp only [reported, absent, Option.elim_none] at h
  linarith

theorem payment_bounded (r : Submitted n bound) (i : Fin n) :
    0 ≤ R.payment (R.choose (reported r)) i ∧ R.payment (R.choose (reported r)) i ≤ bound := by
  by_cases member : i ∈ R.choose (reported r)
  · simp only [payment, if_pos member]
    refine ⟨R.nonnegative _ i, (R.choose_affordable (reported r) i member).trans ?_⟩
    cases h : r i with
    | none =>
      simp only [reported, h, Option.elim_none]
      have : (0 : ℚ) ≤ bound := Nat.cast_nonneg _
      linarith
    | some b =>
      simp only [reported, h, Option.elim_some]
      exact_mod_cast (show b.val ≤ bound by have := b.isLt; omega)
  · simp [payment, member]

theorem escrow_conservation (r : Submitted n bound) :
    (∑ i, ((bound : ℚ) - R.payment (R.choose (reported r)) i)) +
      (∑ i, R.payment (R.choose (reported r)) i) = n * (bound : ℚ) := by
  simp [Finset.sum_sub_distrib]

end Rule
end Dovetail.Mechanisms.CostSharing
