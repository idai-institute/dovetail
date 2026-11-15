import Dovetail.Core
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Parameterized second-price auction: any finite number of bidders, unbounded
natural-number currency, abstention, and fixed index priority. Proofs are symbolic,
not enumeration. Monetary units can represent any chosen fixed decimal precision. -/
noncomputable section
namespace Dovetail.Examples.AuctionMechanism
open scoped BigOperators Classical
variable {n : ℕ}
abbrev Reports (n : ℕ) := Fin n → Option ℕ

def Wins (r : Reports n) (i : Fin n) : Prop :=
  ∃ b, r i = some b ∧ ∀ j c, r j = some c → c ≤ b ∧ (c = b → i ≤ j)

theorem wins_unique {r : Reports n} {i j : Fin n} (hi : Wins r i) (hj : Wins r j) : i = j := by
  obtain ⟨b, hb, hmax⟩ := hi
  obtain ⟨c, hc, hmax'⟩ := hj
  have eq : c = b := Nat.le_antisymm (hmax j c hc).1 (hmax' i b hb).1
  exact le_antisymm ((hmax j c hc).2 eq) ((hmax' i b hb).2 eq.symm)

theorem exists_winner {r : Reports n} (participant : ∃ i b, r i = some b) : ∃ i, Wins r i := by
  let bidders := Finset.univ.filter (fun i => (r i).isSome)
  have nonempty : bidders.Nonempty := by
    obtain ⟨i, b, hb⟩ := participant
    exact ⟨i, by simp [bidders, hb]⟩
  obtain ⟨top, htop, maximal⟩ := bidders.exists_max_image (fun i => (r i).getD 0) nonempty
  have present : (r top).isSome := (Finset.mem_filter.mp htop).2
  obtain ⟨b, hb⟩ : ∃ b, r top = some b := by cases h : r top <;> simp_all
  let ties := bidders.filter (fun i => r i = some b)
  have hn : ties.Nonempty := ⟨top, by simp [ties, htop, hb]⟩
  let first := ties.min' hn
  have hf := Finset.mem_filter.mp (ties.min'_mem hn)
  refine ⟨first, b, hf.2, ?_⟩
  intro j c hc
  have hj : j ∈ bidders := by simp [bidders, hc]
  refine ⟨by simpa [hb, hc] using maximal j hj, ?_⟩
  intro eq
  apply ties.min'_le j
  simp [ties, hj, hc, eq]

def winner (r : Reports n) : Option (Fin n) :=
  if h : ∃ i, Wins r i then some (Classical.choose h) else none

theorem winner_eq_iff (r : Reports n) (i : Fin n) : winner r = some i ↔ Wins r i := by
  unfold winner
  split
  · rename_i h
    constructor
    · intro eq; cases Option.some.inj eq; exact Classical.choose_spec h
    · intro hi; exact congrArg some (wins_unique (Classical.choose_spec h) hi)
  · rename_i h
    constructor
    · intro impossible; cases impossible
    · intro hi; exact False.elim (h ⟨i, hi⟩)

theorem no_sale_iff (r : Reports n) : winner r = none ↔ ∀ i, r i = none := by
  constructor
  · intro hw i
    cases h : r i with
    | none => rfl
    | some b =>
      obtain ⟨j, hj⟩ := exists_winner ⟨i, b, h⟩
      have := (winner_eq_iff r j).mpr hj
      rw [hw] at this
      contradiction
  · intro h
    unfold winner
    split
    · rename_i hw
      obtain ⟨i, b, hi, _⟩ := hw
      rw [h i] at hi
      contradiction
    · rfl

def threshold (r : Reports n) (i : Fin n) : ℕ :=
  Finset.univ.sup (fun j => if j = i then 0 else (r j).getD 0)

theorem threshold_update (r : Reports n) (i : Fin n) (d : Option ℕ) :
    threshold (Function.update r i d) i = threshold r i := by
  apply Finset.sup_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h]

theorem competitor_le (r : Reports n) (i j : Fin n) (hne : j ≠ i) (b : ℕ) (hb : r j = some b) :
    b ≤ threshold r i := by
  have h := Finset.le_sup (s := (Finset.univ : Finset (Fin n)))
    (f := fun j => if j = i then 0 else (r j).getD 0) (Finset.mem_univ j)
  simpa [threshold, hne, hb] using h

theorem winner_threshold {r : Reports n} {i : Fin n} (hi : winner r = some i) :
    ∃ b, r i = some b ∧ threshold r i ≤ b := by
  obtain ⟨b, hb, hmax⟩ := (winner_eq_iff r i).mp hi
  refine ⟨b, hb, Finset.sup_le ?_⟩
  intro j _
  split
  · exact Nat.zero_le _
  · cases hj : r j with
    | none => simp
    | some c => exact (hmax j c hj).1

def price (r : Reports n) : ℕ := (winner r).elim 0 (threshold r)
def utility (value : ℕ) (r : Reports n) (i : Fin n) : ℤ :=
  if winner r = some i then (value : ℤ) - threshold r i else 0

theorem truthful_ir (r : Reports n) (i : Fin n) (value : ℕ) :
    0 ≤ utility value (Function.update r i (some value)) i := by
  unfold utility
  split
  · rename_i hw
    obtain ⟨b, hb, bound⟩ := winner_threshold hw
    have eq : value = b := by simpa using hb
    subst b
    omega
  · exact le_rfl

theorem truthful_loses (r : Reports n) (i : Fin n) (value : ℕ)
    (loses : winner (Function.update r i (some value)) ≠ some i) : value ≤ threshold r i := by
  let truth := Function.update r i (some value)
  obtain ⟨j, hj⟩ := exists_winner (r := truth) ⟨i, value, by simp [truth]⟩
  have hji : j ≠ i := by
    intro eq; subst j
    exact loses ((winner_eq_iff truth i).mpr hj)
  obtain ⟨b, hb, hmax⟩ := hj
  have bound := (hmax i value (by simp [truth])).1
  have report : r j = some b := by simpa [truth, hji] using hb
  exact bound.trans (competitor_le r i j hji b report)

/-- Pointwise in all other reports, including abstentions and arbitrary bid sizes. -/
theorem truthful_dominant (r : Reports n) (i : Fin n) (value : ℕ) (deviation : Option ℕ) :
    utility value (Function.update r i deviation) i ≤
      utility value (Function.update r i (some value)) i := by
  by_cases hw : winner (Function.update r i deviation) = some i
  · by_cases ht : winner (Function.update r i (some value)) = some i
    · simp [utility, hw, ht, threshold_update]
    · have bound := truthful_loses r i value ht
      simp only [utility, if_pos hw, if_neg ht, threshold_update]
      omega
  · simpa only [utility, if_neg hw] using truthful_ir r i value

theorem allocation_maximal {r : Reports n} {i : Fin n} (hw : winner r = some i) :
    ∃ b, r i = some b ∧ ∀ j c, r j = some c → c ≤ b := by
  obtain ⟨b, hb, hmax⟩ := (winner_eq_iff r i).mp hw
  exact ⟨b, hb, fun j c hc => (hmax j c hc).1⟩

theorem efficient (values : Fin n → ℕ) (i : Fin n)
    (hw : winner (fun j => some (values j)) = some i) : ∀ j, values j ≤ values i := by
  obtain ⟨b, hb, hmax⟩ := allocation_maximal hw
  have eq : values i = b := Option.some.inj hb
  intro j
  simpa [eq] using hmax j (values j) rfl

def debit (r : Reports n) (i : Fin n) : ℕ := if winner r = some i then price r else 0

theorem exact_payment_balance (r : Reports n) : ∑ i, debit r i = price r := by
  cases hw : winner r with
  | none => simp [debit, price, hw]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [debit, hw]
    · intro j _ hji
      simp [debit, hw, Ne.symm hji]
    · simp

/-- Escrow covers the admitted bid; the actual second price is no larger. -/
theorem debit_affordable (r : Reports n) (budget : Fin n → ℕ)
    (funded : ∀ i b, r i = some b → b ≤ budget i) (i : Fin n) : debit r i ≤ budget i := by
  unfold debit
  split
  · rename_i hw
    obtain ⟨b, hb, bound⟩ := winner_threshold hw
    simpa [price, hw] using bound.trans (funded i b hb)
  · exact Nat.zero_le _

theorem funded_accounting_identity (r : Reports n) (budget : Fin n → ℕ)
    (funded : ∀ i b, r i = some b → b ≤ budget i) :
    (∑ i, (budget i - debit r i)) + price r = ∑ i, budget i := by
  rw [← exact_payment_balance r, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.sub_add_cancel (debit_affordable r budget funded i)
end Dovetail.Examples.AuctionMechanism
