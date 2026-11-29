import Dovetail.Mechanisms.FiniteReports

/-! Reverse second-price procurement with three suppliers and buyer reserve 4.
A supplier may abstain. Lowest cost wins, lowest index breaks ties, and payment is
the lesser of reserve and the next admitted offer (reserve for a lone supplier).
The buyer prepays four units into trusted escrow; verified delivery is assumed. -/
namespace Dovetail.Examples.UseCases.Procurement
open scoped BigOperators
open Mechanisms
abbrev Player := Fin 3
abbrev Cost := Fin 5
abbrev Reports := Player → Option Cost
abbrev Outcome := Option Player × Cost

def winner (r : Reports) : Option Player :=
  (List.finRange 3).foldl (fun old i => match r i, old with
    | none, _ => old
    | some _, none => some i
    | some c, some j => if c < (r j).getD 4 then some i else old) none

def payment (r : Reports) : Cost :=
  (List.finRange 3).foldl (fun p i => if winner r = some i then p else min p ((r i).getD 4)) 4

def settle (r : Reports) : Outcome := (winner r, payment r)
def payoff (cost : Cost) (out : Outcome) (i : Player) : ℚ :=
  if out.1 = some i then (out.2.val : ℚ) - cost.val else 0

abbrev mechanism : Sealed 3 :=
  ⟨Cost, Cost, Outcome, settle, fun values out i => payoff (values i) out i, fun _ c => .submit c⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def threshold (r : Reports) (i : Player) : Cost :=
  (List.finRange 3).foldl (fun p j => if j = i then p else min p ((r j).getD 4)) 4

theorem threshold_update (r : Reports) (i : Player) (d : Option Cost) :
    threshold (Function.update r i d) i = threshold r i := by
  unfold threshold
  congr 1
  funext p j
  by_cases eq : j = i <;> simp [eq]

/-- The winner is paid its critical threshold: the lowest competing cost, or the buyer's maximum. -/
theorem payment_threshold (r : Reports) (i : Player) (wins : winner r = some i) : payment r = threshold r i := by
  unfold payment threshold
  congr 1
  funext p j
  rw [wins]
  by_cases eq : j = i
  · subst j; simp
  · simp [eq, Ne.symm eq]

theorem threshold_cases : ∀ (r : Reports) (i : Player), r i ≠ none →
    (winner r = some i → (r i).getD 4 ≤ threshold r i) ∧
    (winner r ≠ some i → threshold r i ≤ (r i).getD 4) := by
  decide +kernel

/-- A supplier who reports its true cost never ends with a negative payoff, whatever the others
report. -/
theorem truthful_nonnegative (r : Reports) (i : Player) (cost : Cost) :
    0 ≤ payoff cost (settle (Function.update r i (some cost))) i := by
  by_cases wins : winner (Function.update r i (some cost)) = some i
  · have h := (threshold_cases (Function.update r i (some cost)) i (by simp)).1 wins
    simp only [Function.update_self, Option.getD_some] at h
    have bound : cost.val ≤ (threshold r i).val := by
      simp only [threshold_update] at h
      exact h
    simp only [payoff, settle, wins, if_pos rfl, payment_threshold _ i wins, threshold_update]
    exact sub_nonneg.mpr (by exact_mod_cast bound)
  · simp [payoff, settle, wins]

/-- Reporting one's true cost is a dominant strategy: no alternative report, including abstaining,
gives a supplier a higher payoff. -/
theorem report_dominance : ∀ (cost : Cost) (r : Reports) (i : Player) (d : Option Cost),
    payoff cost (settle (Function.update r i d)) i ≤
      payoff cost (settle (Function.update r i (some cost))) i := by
  intro cost r i d
  by_cases dev : winner (Function.update r i d) = some i
  · by_cases truth : winner (Function.update r i (some cost)) = some i
    · simp only [payoff, settle, dev, truth, if_pos rfl, payment_threshold _ i dev,
        payment_threshold _ i truth, threshold_update]
      exact le_rfl
    · have h := (threshold_cases (Function.update r i (some cost)) i (by simp)).2 truth
      simp only [Function.update_self, Option.getD_some, threshold_update] at h
      have bound : (threshold r i).val ≤ cost.val := h
      simp only [payoff, settle, dev, if_pos rfl, truth, if_neg truth,
        payment_threshold _ i dev, threshold_update]
      exact sub_nonpos.mpr (by exact_mod_cast bound)
  · simpa [payoff, settle, dev] using truthful_nonnegative r i cost

/-- The procurement mechanism is dominant-strategy truthful. -/
theorem dominant : mechanism.Dominant := fun values r i d => report_dominance (values i) r i d

/-- The procurement mechanism is individually rational: truthful suppliers never lose. -/
theorem participation : mechanism.IndividuallyRational := by
  intro values i
  have h := truthful_nonnegative (fun j => some (values j)) i (values i)
  simp only [Function.update_eq_self] at h
  exact h

/-- The winner submitted the lowest reported cost. -/
theorem efficient : ∀ (r : Reports) (i : Player), winner r = some i →
    ∃ cost, r i = some cost ∧ ∀ j c, r j = some c → cost ≤ c := by decide +kernel

def buyer (out : Outcome) : ℕ := if out.1.isSome then 4 - out.2.val else 4
def supplier (out : Outcome) (i : Player) : ℕ := if out.1 = some i then out.2.val else 0

/-- Money is conserved: the buyer and the suppliers always hold 4 in total. -/
theorem accounting_identity : ∀ out : Outcome, buyer out + ∑ i, supplier out i = 4 := by decide +kernel

theorem payoff_bounded : ∀ (cost : Cost) (out : Outcome) (i : Player), |payoff cost out i| ≤ 4 := by
  decide +kernel

end Dovetail.Examples.UseCases.Procurement
