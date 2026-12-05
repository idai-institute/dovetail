import Dovetail.Finance.MarketMaker.Ordering

/-! Composition: an application that values tokens.

A lender shares the ledger with the pool. Account 0 is a borrower and account 1
is the lender. A loan takes collateral in the first token and pays out the second
token, at a fixed fraction of the collateral's value as given by the lender's
oracle. The borrower may also swap against the pool, in any order.

Safety composes for free: every step of the combined system preserves the
pool's invariant. Incentives compose under a condition. If the oracle never
values the first token above the external price, in any state, then no sequence
of swaps and loans leaves the borrower better off at that price. An oracle fixed
at the external price satisfies the condition. The pool's own spot price does
not: on a concrete instance the borrower moves the price, borrows against
collateral valued at the moved price, moves it back, and profits at the lender's
expense.

Strategies here are finite sequences of swaps and loans by one account. The
service is deterministic, so an adaptive program reduces to such a sequence. -/
namespace Dovetail.Finance.MarketMaker
open scoped BigOperators
set_option maxRecDepth 8192

variable {T1 T2 L F : ℚ}

/-- The pool being aligned with a price makes that price positive. -/
theorem price_pos_of_aligned {p : Pool} {price : ℚ} (valid : p.Valid)
    (aligned : price * p.first = p.second) : 0 < price := by
  by_contra negative
  have flipped := mul_nonneg (neg_nonneg.mpr (not_lt.mp negative)) valid.1.le
  nlinarith [flipped, aligned, valid.2.1]

/-- From a pool aligned with the external price and two accounts that hold no
shares, the two accounts are together worth no more than at the start. -/
theorem pair_worth {start s : Ledger 2} {price : ℚ}
    (h0 : Sound T1 T2 L start.pool.perShare start) (h : Sound T1 T2 L start.pool.perShare s)
    (aligned : price * start.pool.first = start.pool.second)
    (noShares : ∀ i, start.stake i = 0) :
    worth price s 0 + worth price s 1 ≤ worth price start 0 + worth price start 1 := by
  have noStake : ∑ i, start.stake i = 0 := Finset.sum_eq_zero (fun i _ => noShares i)
  have price_pos := price_pos_of_aligned h0.pool aligned
  have locked : 0 ≤ L := by
    have total := h0.shares
    rw [noStake, sub_zero] at total
    linarith [h0.pool.2.2]
  have bound := wealth_le h0 h aligned locked
  have startTokens : ∑ i, (price * start.first i + start.second i) =
      price * start.first 0 + start.second 0 + (price * start.first 1 + start.second 1) :=
    Fin.sum_univ_two _
  have endTokens : ∑ i, (price * s.first i + s.second i) =
      price * s.first 0 + s.second 0 + (price * s.first 1 + s.second 1) := Fin.sum_univ_two _
  have startWealth : start.wealth price =
      ∑ i, (price * start.first i + start.second i) +
        (∑ i, start.stake i) * start.pool.claim price := rfl
  have endWealth : s.wealth price =
      ∑ i, (price * s.first i + s.second i) + (∑ i, s.stake i) * s.pool.claim price := rfl
  have stakes : 0 ≤ ∑ i, s.stake i := Finset.sum_nonneg (fun i _ => (h.holdings i).2.2)
  have claim : 0 ≤ s.pool.claim price :=
    div_nonneg (add_nonneg (mul_nonneg price_pos.le h.pool.1.le) h.pool.2.1.le) h.pool.2.2.le
  have extra := mul_nonneg stakes claim
  rw [startWealth, endWealth, noStake, zero_mul, add_zero, startTokens, endTokens] at bound
  show price * s.first 0 + s.second 0 + (price * s.first 1 + s.second 1) ≤
    price * start.first 0 + start.second 0 + (price * start.first 1 + start.second 1)
  linarith

/-- A loan: collateral `c` of the first token moves from the borrower to the
lender, and `loan` of the second token moves back. -/
def Ledger.lend (s : Ledger 2) (c loan : ℚ) : Ledger 2 where
  pool := s.pool
  first := credit (credit s.first 0 (-c)) 1 c
  second := credit (credit s.second 0 loan) 1 (-loan)
  stake := s.stake

/-- A loan with nonnegative collateral and amount, which the borrower can cover from its first
token and the lender can fund from its second, preserves the ledger's invariant. -/
theorem Ledger.lend_sound {s : Ledger 2} {c loan : ℚ} (h : Sound T1 T2 L F s) (hc : 0 ≤ c)
    (afford : c ≤ s.first 0) (hl : 0 ≤ loan) (funded : loan ≤ s.second 1) :
    Sound T1 T2 L F (s.lend c loan) where
  pool := h.pool
  first := by
    show s.pool.first + ∑ i, credit (credit s.first 0 (-c)) 1 c i = T1
    rw [sum_credit, sum_credit]
    linarith [h.first]
  second := by
    show s.pool.second + ∑ i, credit (credit s.second 0 loan) 1 (-loan) i = T2
    rw [sum_credit, sum_credit]
    linarith [h.second]
  shares := h.shares
  product := h.product
  holdings := by
    have one : (1 : Fin 2) ≠ 0 := by decide
    intro i
    refine ⟨?_, ?_, (h.holdings i).2.2⟩
    · show 0 ≤ credit (credit s.first 0 (-c)) 1 c i
      refine credit_nonneg (credit_nonneg (fun j => (h.holdings j).1) (by linarith)) ?_ i
      rw [credit_other one]
      linarith [(h.holdings 1).1]
    · show 0 ≤ credit (credit s.second 0 loan) 1 (-loan) i
      refine credit_nonneg
        (credit_nonneg (fun j => (h.holdings j).2.1) (by linarith [(h.holdings 0).2.1])) ?_ i
      rw [credit_other one]
      linarith

/-- The lender's rule: lend `ratio` times the oracle's value of the collateral,
if the borrower has the collateral and the lender has the funds. -/
def Ledger.tryLend (ratio : ℚ) (oracle : Ledger 2 → ℚ) (s : Ledger 2) (c : ℚ) : Ledger 2 :=
  if 0 ≤ c ∧ c ≤ s.first 0 ∧ 0 ≤ ratio * oracle s * c ∧ ratio * oracle s * c ≤ s.second 1 then
    s.lend c (ratio * oracle s * c)
  else s

/-- The combined system: the pool's fee, the lender's loan-to-value ratio, and
the lender's oracle for the price of the first token. -/
structure Venue where
  keep : ℚ
  ratio : ℚ
  oracle : Ledger 2 → ℚ

/-- What the borrower can do. -/
inductive Act where
  | sellFirst (amount : ℚ)
  | sellSecond (amount : ℚ)
  | borrow (collateral : ℚ)

namespace Venue

def step (V : Venue) (s : Ledger 2) : Act → Ledger 2
  | .sellFirst a => (handle V.keep (.swapFirst 0 a 0) s).1
  | .sellSecond b => (handle V.keep (.swapSecond 0 b 0) s).1
  | .borrow c => s.tryLend V.ratio V.oracle c

def run (V : Venue) (acts : List Act) (s : Ledger 2) : Ledger 2 := acts.foldl V.step s

/-- The condition under which incentive results carry over: in no state does
the application value the first token above the external price. -/
def Conservative (V : Venue) (price : ℚ) : Prop := ∀ s, V.oracle s ≤ price

/-- Safety composes: every step of the combined system keeps the pool's invariant. -/
theorem step_sound (V : Venue) (hk0 : 0 ≤ V.keep) (hk1 : V.keep ≤ 1) (s : Ledger 2) (act : Act)
    (h : Sound T1 T2 L F s) : Sound T1 T2 L F (V.step s act) := by
  cases act with
  | sellFirst a => exact handle_sound hk0 hk1 _ s h
  | sellSecond b => exact handle_sound hk0 hk1 _ s h
  | borrow c =>
    show Sound T1 T2 L F (s.tryLend V.ratio V.oracle c)
    unfold Ledger.tryLend
    split_ifs with accept
    · exact Ledger.lend_sound h accept.1 accept.2.1 accept.2.2.1 accept.2.2.2
    · exact h

/-- With the pool's fee factor in the unit interval, every sequence of swaps and loans by the
borrower preserves the ledger's invariant. -/
theorem run_sound (V : Venue) (hk0 : 0 ≤ V.keep) (hk1 : V.keep ≤ 1) (acts : List Act)
    (s : Ledger 2) (h : Sound T1 T2 L F s) : Sound T1 T2 L F (V.run acts s) := by
  induction acts generalizing s with
  | nil => exact h
  | cons act rest ih => exact ih (V.step s act) (step_sound V hk0 hk1 s act h)

/-- With a conservative oracle no step makes the lender poorer at the external price. -/
theorem step_lender (V : Venue) {price : ℚ} (hprice : 0 ≤ price) (hr0 : 0 ≤ V.ratio)
    (hr1 : V.ratio ≤ 1) (conservative : V.Conservative price) (s : Ledger 2) (act : Act) :
    worth price s 1 ≤ worth price (V.step s act) 1 := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  cases act with
  | sellFirst a =>
    have kept := Ledger.trySwapFirst_keeps V.keep s one a 0
    refine le_of_eq ?_
    show price * s.first 1 + s.second 1 =
      price * (s.trySwapFirst V.keep 0 a 0).1.first 1 + (s.trySwapFirst V.keep 0 a 0).1.second 1
    rw [kept.1, kept.2]
  | sellSecond b =>
    have kept := Ledger.trySwapSecond_keeps V.keep s one b 0
    refine le_of_eq ?_
    show price * s.first 1 + s.second 1 =
      price * (s.trySwapSecond V.keep 0 b 0).1.first 1 +
        (s.trySwapSecond V.keep 0 b 0).1.second 1
    rw [kept.1, kept.2]
  | borrow c =>
    show price * s.first 1 + s.second 1 ≤
      price * (s.tryLend V.ratio V.oracle c).first 1 + (s.tryLend V.ratio V.oracle c).second 1
    unfold Ledger.tryLend
    split_ifs with accept
    · have gotFirst : (s.lend c (V.ratio * V.oracle s * c)).first 1 = s.first 1 + c := by
        show credit (credit s.first 0 (-c)) 1 c 1 = s.first 1 + c
        rw [credit_same, credit_other one]
      have gotSecond : (s.lend c (V.ratio * V.oracle s * c)).second 1 =
          s.second 1 + -(V.ratio * V.oracle s * c) := by
        show credit (credit s.second 0 (V.ratio * V.oracle s * c)) 1
          (-(V.ratio * V.oracle s * c)) 1 = s.second 1 + -(V.ratio * V.oracle s * c)
        rw [credit_same, credit_other one]
      rw [gotFirst, gotSecond]
      have priced := mul_le_mul_of_nonneg_left (conservative s) (mul_nonneg hr0 accept.1)
      have margin := mul_nonneg (mul_nonneg hprice accept.1) (sub_nonneg.mpr hr1)
      nlinarith [priced, margin]
    · exact le_refl _

/-- If the lender's oracle never values the first token above a nonnegative external price and
its loan-to-value ratio is in the unit interval, no sequence of swaps and loans leaves the lender
worth less at that price. -/
theorem run_lender (V : Venue) {price : ℚ} (hprice : 0 ≤ price) (hr0 : 0 ≤ V.ratio)
    (hr1 : V.ratio ≤ 1) (conservative : V.Conservative price) (acts : List Act) (s : Ledger 2) :
    worth price s 1 ≤ worth price (V.run acts s) 1 := by
  induction acts generalizing s with
  | nil => exact le_refl _
  | cons act rest ih =>
    exact le_trans (step_lender V hprice hr0 hr1 conservative s act) (ih (V.step s act))

/-- Conditions for the composition result. -/
structure Safe (V : Venue) (start : Ledger 2) (price : ℚ) : Prop where
  keep_nonneg : 0 ≤ V.keep
  keep_le_one : V.keep ≤ 1
  ratio_nonneg : 0 ≤ V.ratio
  ratio_le_one : V.ratio ≤ 1
  pool : start.pool.Valid
  holdings : ∀ i, 0 ≤ start.first i ∧ 0 ≤ start.second i ∧ start.stake i = 0
  aligned : price * start.pool.first = start.pool.second
  conservative : V.Conservative price

/-- Incentives compose under the condition: with a conservative oracle, no
sequence of swaps and loans leaves the borrower better off at the external price. -/
theorem attacker_bound (V : Venue) (start : Ledger 2) (price : ℚ) (safe : V.Safe start price)
    (acts : List Act) : worth price (V.run acts start) 0 ≤ worth price start 0 := by
  have h0 := sound_initial start safe.pool
    (fun i => ⟨(safe.holdings i).1, (safe.holdings i).2.1, le_of_eq (safe.holdings i).2.2.symm⟩)
  have h := run_sound V safe.keep_nonneg safe.keep_le_one acts start h0
  have pair := pair_worth h0 h safe.aligned (fun i => (safe.holdings i).2.2)
  have price_pos := price_pos_of_aligned safe.pool safe.aligned
  have lender := run_lender V price_pos.le safe.ratio_nonneg safe.ratio_le_one
    safe.conservative acts start
  linarith

end Venue

/-- A borrower with 1000 of each token, a lender with 2000 of the second, and a
pool of 1000 of each. -/
def bank : Ledger 2 := ⟨⟨1000, 1000, 1000⟩, ![1000, 0], ![1000, 2000], ![0, 0]⟩

/-- A lender that reads the pool's spot price, lending four fifths of the value. -/
def spotVenue : Venue := ⟨997 / 1000, 4 / 5, fun s => s.pool.second / s.pool.first⟩

/-- The same lender with its oracle fixed at the external price. -/
def fixedVenue : Venue := ⟨997 / 1000, 4 / 5, fun _ => 1⟩

/-- Push the price of the first token up, borrow against it, push the price back. -/
def attack : List Act := [.sellSecond 500, .borrow 1000, .sellFirst 332]

/-- Against the spot-price oracle the attack is strictly profitable. -/
theorem oracle_attack : worth 1 bank 0 < worth 1 (spotVenue.run attack bank) 0 := by
  decide +kernel

/-- It is paid for by the lender. -/
theorem oracle_attack_cost : worth 1 (spotVenue.run attack bank) 1 < worth 1 bank 1 := by
  decide +kernel

/-- The spot price is not a conservative oracle. -/
theorem spot_not_conservative : ¬ spotVenue.Conservative 1 :=
  fun h => absurd (h ⟨⟨1, 2, 1⟩, ![0, 0], ![0, 0], ![0, 0]⟩) (by decide +kernel)

/-- The lender whose oracle is fixed at the external price of one meets the conditions of the
composition result on the sample ledger. -/
theorem fixed_safe : fixedVenue.Safe bank 1 where
  keep_nonneg := by decide +kernel
  keep_le_one := by decide +kernel
  ratio_nonneg := by decide +kernel
  ratio_le_one := by decide +kernel
  pool := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  holdings := by decide +kernel
  aligned := by decide +kernel
  conservative := fun _ => le_refl _

/-- Against the fixed oracle nothing the borrower does is profitable. -/
theorem fixed_venue_resists (acts : List Act) :
    worth 1 (fixedVenue.run acts bank) 0 ≤ worth 1 bank 0 :=
  Venue.attacker_bound fixedVenue bank 1 fixed_safe acts

end Dovetail.Finance.MarketMaker
