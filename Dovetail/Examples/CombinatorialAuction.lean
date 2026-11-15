import Dovetail.Mechanisms.Combinatorial.Scenarios
import Dovetail.Protocol.CertificateBuilders
import Dovetail.Participation

noncomputable section
namespace Dovetail.Examples.CombinatorialAuction
open scoped BigOperators
open Mechanisms.Combinatorial
open Mechanisms.Combinatorial.Scenarios
open Verification
set_option maxRecDepth 32768

def setup := Mechanisms.Combinatorial.setup menu 20

def extra : List (Requirement setup.model) := [
  ⟨"solver/complete-resource-enumeration", ∀ n m (a : Assignment n m), a ∈ allAssignments n m⟩,
  ⟨"solver/exact-optimum-in-public-range", ∀ (O : Type) (M : Optimization.Menu O) (score : O → ℚ) a,
    a ∈ M.candidates → score a ≤ score (M.maximize score)⟩,
  ⟨"theory/unbounded-bundle-DSIC", ∀ n m (M : Optimization.Menu (Assignment n m))
    (v r : Fin n → Valuation m) i alternative,
    payoff M (values v) (values (Function.update r i alternative)) i ≤
      payoff M (values v) (values (Function.update r i (v i))) i⟩,
  ⟨"theory/global-feasible-welfare-optimality", ∀ n m (allowed : Assignment n m → Bool)
    (v : Fin n → Valuation m) a, allowed a = true →
    (∑ i, v i (Mechanisms.Combinatorial.bundle a i)) ≤
      ∑ i, v i (Mechanisms.Combinatorial.bundle (allocate (fullMenu n m allowed) (values v)) i)⟩,
  ⟨"allocation/public-constraints", ∀ n m (allowed : Assignment n m → Bool),
    allowed (emptyAssignment n m) = true → ∀ v : Fin n → Valuation m,
      allowed (allocate (fullMenu n m allowed) (values v)) = true⟩,
  ⟨"allocation/no-double-allocation", ∀ n m (a : Assignment n m) i j item,
    item ∈ Mechanisms.Combinatorial.bundle a i → item ∈ Mechanisms.Combinatorial.bundle a j → i = j⟩,
  ⟨"incentives/report-DSIC", (mechanism menu 20).Dominant⟩,
  ⟨"incentives/arbitrary-memory-unilateral-attacks", setup.MemoryIncentive⟩,
  ⟨"participation/ex-post-IR", (mechanism menu 20).IndividuallyRational⟩,
  ⟨"participation/actual-abstention", (mechanism menu 20).AbstentionIR⟩,
  ⟨"payments/nonnegative-revenue", ∀ r : Submitted 3 2 20, 0 ≤ ∑ i, charge menu (reported r) i⟩,
  ⟨"payments/escrow-accounting-identity", ∀ r : Submitted 3 2 20,
    (∑ i, ((20 : ℚ) - (settle menu r).payments i)) + (∑ i, (settle menu r).payments i) = 60⟩,
  ⟨"payments/escrow-solvency", ∀ (r : Submitted 3 2 20) i, 0 ≤ (20 : ℚ) - (settle menu r).payments i⟩,
  ⟨"trace/complementary-jobs-optimal-split", result.assignment 0 = some 1 ∧ result.assignment 1 = some 2 ∧
    result.payments 0 = 0 ∧ result.payments 1 = 4 ∧ result.payments 2 = 4⟩,
  ⟨"boundary/colluding-winners-profit", (settle menu colluding).assignment = result.assignment ∧
    outcomeUtility trueValues result 1 = 2 ∧ outcomeUtility trueValues result 2 = 2 ∧
    outcomeUtility trueValues (settle menu colluding) 1 = 6 ∧ outcomeUtility trueValues (settle menu colluding) 2 = 6⟩,
  ⟨"mutation/greedy-optimizer-breaks-DSIC", greedyUtility reports 1 = 0 ∧ greedyUtility profitableLie 1 = 2⟩,
  ⟨"boundary/restricted-menu-loses-welfare", (∑ i, reported reports i (allocate restrictedMenu (reported reports))) = 10 ∧
    (∑ i, reported reports i result.assignment) = 12⟩]

abbrev bundle : Bundle 3 := setup.privateBundle extra (by decide)

theorem certificate : Certificate bundle := by
  apply setup.privateCertificate extra (by decide)
  intro r member
  simp only [extra, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact enumeration_complete
  · exact fun _ => Optimization.Menu.maximize_optimal
  · exact fun _ _ => bundle_truthfulness
  · exact fun _ _ => allocation_efficient
  · exact fun _ _ => allocation_feasible
  · exact fun _ _ => exclusive
  · exact dominant menu 20
  · exact arbitrary_memory_incentive menu 20
  · exact participation menu 20
  · exact Mechanisms.Sealed.dominant_abstentionIR _ (dominant menu 20)
  · exact fun r => nonnegative_revenue menu (reported r)
  · intro r
    calc
      _ = (3 : ℚ) * 20 := escrow_accounting_identity menu r
      _ = 60 := by norm_num
  · exact solvent menu
  · exact optimal_split
  · exact coalition_attack
  · exact greedy_breaks_truthfulness
  · exact restricted_range_loss
end Dovetail.Examples.CombinatorialAuction
