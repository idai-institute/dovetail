import Dovetail.Finance.MarketMaker.Pool
import Dovetail.Protocol.Invariant
import Mathlib.Tactic.SplitIfs

/-! The market maker as a component.

The interface has seven calls: a swap in each direction with a stated minimum
output, a quote in each direction, a deposit, a withdrawal, and a read of the
reserves. Each mutating call names the account it acts for; authentication of
that account is an assumption on the port. The state holds the pool and, for
every account, its balance of both tokens and its shares. A client program sees
none of it, only the replies.

A call that cannot be honoured changes nothing: a swap whose input the account
lacks or whose output would be below the stated minimum, a deposit the account
cannot fund, a withdrawal of shares it does not hold. The last share can never
be withdrawn, so the pool is never emptied.

`Sound` is the invariant. It holds after every client program, however adaptive
or randomised: both tokens are conserved, shares are accounted for, the pool is
valid, no balance is negative, and the product per share squared has not fallen
below its starting level. -/
namespace Dovetail.Finance.MarketMaker
open scoped BigOperators
open Dovetail.Protocol

variable {k : ℕ} {r a b d q m T1 T2 L F : ℚ}

/-- Add `δ` to the entry of one account. -/
def credit (f : Fin k → ℚ) (who : Fin k) (δ : ℚ) : Fin k → ℚ :=
  fun i => f i + (if i = who then δ else 0)

/-- Summing over the accounts a table that is `δ` at one account and zero elsewhere gives `δ`. -/
theorem sum_indicator (who : Fin k) (δ : ℚ) : ∑ i, (if i = who then δ else 0) = δ := by
  have single : ∑ i, (if i = who then δ else 0) = (if who = who then δ else 0) := by
    refine Finset.sum_eq_single who ?_ ?_
    · intro j _ other
      exact ite_eq_right other
    · intro absent
      exact absurd (Finset.mem_univ who) absent
  rw [single]
  exact ite_eq_left rfl

/-- Crediting one account by `δ` raises the total over all accounts by `δ`. -/
theorem sum_credit (f : Fin k → ℚ) (who : Fin k) (δ : ℚ) :
    ∑ i, credit f who δ i = (∑ i, f i) + δ := by
  show ∑ i, (f i + (if i = who then δ else 0)) = (∑ i, f i) + δ
  rw [Finset.sum_add_distrib, sum_indicator]

/-- If every entry is nonnegative and the credited account's entry stays nonnegative, every entry
is nonnegative after the credit. -/
theorem credit_nonneg {f : Fin k → ℚ} {who : Fin k} {δ : ℚ} (hf : ∀ i, 0 ≤ f i)
    (hw : 0 ≤ f who + δ) (i : Fin k) : 0 ≤ credit f who δ i := by
  show 0 ≤ f i + (if i = who then δ else 0)
  split_ifs with same
  · rw [same]
    exact hw
  · rw [add_zero]
    exact hf i

/-- The state of the component. -/
structure Ledger (k : ℕ) where
  pool : Pool
  first : Fin k → ℚ
  second : Fin k → ℚ
  stake : Fin k → ℚ

/-- The invariant: valid pool, conservation of both tokens, accounting of shares,
the product per share squared at or above `F`, and no negative balance. -/
structure Sound (T1 T2 L F : ℚ) (s : Ledger k) : Prop where
  pool : s.pool.Valid
  first : s.pool.first + ∑ i, s.first i = T1
  second : s.pool.second + ∑ i, s.second i = T2
  shares : s.pool.shares - ∑ i, s.stake i = L
  product : F ≤ s.pool.perShare
  holdings : ∀ i, 0 ≤ s.first i ∧ 0 ≤ s.second i ∧ 0 ≤ s.stake i

namespace Ledger
variable {s : Ledger k} {who : Fin k}

def swapFirst (r : ℚ) (s : Ledger k) (who : Fin k) (a : ℚ) : Ledger k where
  pool := s.pool.sellFirst r a
  first := credit s.first who (-a)
  second := credit s.second who (output r s.pool.first s.pool.second a)
  stake := s.stake

def swapSecond (r : ℚ) (s : Ledger k) (who : Fin k) (b : ℚ) : Ledger k where
  pool := s.pool.sellSecond r b
  first := credit s.first who (output r s.pool.second s.pool.first b)
  second := credit s.second who (-b)
  stake := s.stake

def add (s : Ledger k) (who : Fin k) (d : ℚ) : Ledger k where
  pool := s.pool.deposit d
  first := credit s.first who (-d)
  second := credit s.second who (-(d * s.pool.second / s.pool.first))
  stake := credit s.stake who (d * s.pool.shares / s.pool.first)

def remove (s : Ledger k) (who : Fin k) (q : ℚ) : Ledger k where
  pool := s.pool.withdraw q
  first := credit s.first who (q * s.pool.first / s.pool.shares)
  second := credit s.second who (q * s.pool.second / s.pool.shares)
  stake := credit s.stake who (-q)

/-- With the fee factor in the unit interval, a swap of a nonnegative amount of the first token
that the account can afford preserves the ledger's invariant. -/
theorem swapFirst_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) (ha : 0 ≤ a)
    (afford : a ≤ s.first who) : Sound T1 T2 L F (s.swapFirst r who a) where
  pool := Pool.sellFirst_valid hr0 h.pool ha
  first := by
    show s.pool.first + a + ∑ i, credit s.first who (-a) i = T1
    rw [sum_credit]
    linarith [h.first]
  second := by
    show s.pool.second - output r s.pool.first s.pool.second a +
      ∑ i, credit s.second who (output r s.pool.first s.pool.second a) i = T2
    rw [sum_credit]
    linarith [h.second]
  shares := h.shares
  product := le_trans h.product (Pool.sellFirst_perShare hr0 hr1 h.pool ha)
  holdings := by
    intro i
    refine ⟨?_, ?_, (h.holdings i).2.2⟩
    · show 0 ≤ credit s.first who (-a) i
      exact credit_nonneg (fun j => (h.holdings j).1) (by linarith) i
    · show 0 ≤ credit s.second who (output r s.pool.first s.pool.second a) i
      exact credit_nonneg (fun j => (h.holdings j).2.1)
        (by linarith [(h.holdings who).2.1, output_nonneg hr0 h.pool.1 h.pool.2.1.le ha]) i

/-- With the fee factor in the unit interval, a swap of a nonnegative amount of the second token
that the account can afford preserves the ledger's invariant. -/
theorem swapSecond_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) (hb : 0 ≤ b)
    (afford : b ≤ s.second who) : Sound T1 T2 L F (s.swapSecond r who b) where
  pool := Pool.sellSecond_valid hr0 h.pool hb
  first := by
    show s.pool.first - output r s.pool.second s.pool.first b +
      ∑ i, credit s.first who (output r s.pool.second s.pool.first b) i = T1
    rw [sum_credit]
    linarith [h.first]
  second := by
    show s.pool.second + b + ∑ i, credit s.second who (-b) i = T2
    rw [sum_credit]
    linarith [h.second]
  shares := h.shares
  product := le_trans h.product (Pool.sellSecond_perShare hr0 hr1 h.pool hb)
  holdings := by
    intro i
    refine ⟨?_, ?_, (h.holdings i).2.2⟩
    · show 0 ≤ credit s.first who (output r s.pool.second s.pool.first b) i
      exact credit_nonneg (fun j => (h.holdings j).1)
        (by linarith [(h.holdings who).1, output_nonneg hr0 h.pool.2.1 h.pool.1.le hb]) i
    · show 0 ≤ credit s.second who (-b) i
      exact credit_nonneg (fun j => (h.holdings j).2.1) (by linarith) i

/-- A deposit of a nonnegative amount of the first token that the account can afford, when it can
also afford the matching amount of the second, preserves the ledger's invariant. -/
theorem add_sound (h : Sound T1 T2 L F s) (hd : 0 ≤ d) (afford : d ≤ s.first who)
    (matching : d * s.pool.second / s.pool.first ≤ s.second who) :
    Sound T1 T2 L F (s.add who d) where
  pool := Pool.deposit_valid h.pool hd
  first := by
    show s.pool.first + d + ∑ i, credit s.first who (-d) i = T1
    rw [sum_credit]
    linarith [h.first]
  second := by
    show s.pool.second + d * s.pool.second / s.pool.first +
      ∑ i, credit s.second who (-(d * s.pool.second / s.pool.first)) i = T2
    rw [sum_credit]
    linarith [h.second]
  shares := by
    show s.pool.shares + d * s.pool.shares / s.pool.first -
      ∑ i, credit s.stake who (d * s.pool.shares / s.pool.first) i = L
    rw [sum_credit]
    linarith [h.shares]
  product := le_of_le_of_eq h.product (Pool.deposit_perShare h.pool hd).symm
  holdings := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ credit s.first who (-d) i
      exact credit_nonneg (fun j => (h.holdings j).1) (by linarith) i
    · show 0 ≤ credit s.second who (-(d * s.pool.second / s.pool.first)) i
      exact credit_nonneg (fun j => (h.holdings j).2.1) (by linarith) i
    · show 0 ≤ credit s.stake who (d * s.pool.shares / s.pool.first) i
      exact credit_nonneg (fun j => (h.holdings j).2.2)
        (by linarith [(h.holdings who).2.2,
          div_nonneg (mul_nonneg hd h.pool.2.2.le) h.pool.1.le]) i

/-- A withdrawal of a nonnegative number of shares that the account holds, fewer than all the
pool's shares, preserves the ledger's invariant. -/
theorem remove_sound (h : Sound T1 T2 L F s) (hq : 0 ≤ q) (held : q ≤ s.stake who)
    (partial_ : q < s.pool.shares) : Sound T1 T2 L F (s.remove who q) where
  pool := Pool.withdraw_valid h.pool partial_
  first := by
    show s.pool.first - q * s.pool.first / s.pool.shares +
      ∑ i, credit s.first who (q * s.pool.first / s.pool.shares) i = T1
    rw [sum_credit]
    linarith [h.first]
  second := by
    show s.pool.second - q * s.pool.second / s.pool.shares +
      ∑ i, credit s.second who (q * s.pool.second / s.pool.shares) i = T2
    rw [sum_credit]
    linarith [h.second]
  shares := by
    show s.pool.shares - q - ∑ i, credit s.stake who (-q) i = L
    rw [sum_credit]
    linarith [h.shares]
  product := le_of_le_of_eq h.product (Pool.withdraw_perShare h.pool partial_).symm
  holdings := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ credit s.first who (q * s.pool.first / s.pool.shares) i
      exact credit_nonneg (fun j => (h.holdings j).1)
        (by linarith [(h.holdings who).1,
          div_nonneg (mul_nonneg hq h.pool.1.le) h.pool.2.2.le]) i
    · show 0 ≤ credit s.second who (q * s.pool.second / s.pool.shares) i
      exact credit_nonneg (fun j => (h.holdings j).2.1)
        (by linarith [(h.holdings who).2.1,
          div_nonneg (mul_nonneg hq h.pool.2.1.le) h.pool.2.2.le]) i
    · show 0 ≤ credit s.stake who (-q) i
      exact credit_nonneg (fun j => (h.holdings j).2.2) (by linarith) i

/-- A swap of the first token: executed if the account can fund it and the
output reaches the stated minimum; otherwise nothing changes and the reply is zero. -/
def trySwapFirst (r : ℚ) (s : Ledger k) (who : Fin k) (a m : ℚ) : Ledger k × ℚ :=
  if 0 ≤ a ∧ a ≤ s.first who ∧ m ≤ output r s.pool.first s.pool.second a then
    (s.swapFirst r who a, output r s.pool.first s.pool.second a)
  else (s, 0)

def trySwapSecond (r : ℚ) (s : Ledger k) (who : Fin k) (b m : ℚ) : Ledger k × ℚ :=
  if 0 ≤ b ∧ b ≤ s.second who ∧ m ≤ output r s.pool.second s.pool.first b then
    (s.swapSecond r who b, output r s.pool.second s.pool.first b)
  else (s, 0)

/-- A deposit of `d` of the first token with the matching amount of the second.
The reply is the number of shares issued. -/
def tryAdd (s : Ledger k) (who : Fin k) (d : ℚ) : Ledger k × ℚ :=
  if 0 ≤ d ∧ d ≤ s.first who ∧ d * s.pool.second / s.pool.first ≤ s.second who then
    (s.add who d, d * s.pool.shares / s.pool.first)
  else (s, 0)

/-- A withdrawal of `q` shares. The reply is the amount of each token returned. -/
def tryRemove (s : Ledger k) (who : Fin k) (q : ℚ) : Ledger k × (ℚ × ℚ) :=
  if 0 ≤ q ∧ q ≤ s.stake who ∧ q < s.pool.shares then
    (s.remove who q, (q * s.pool.first / s.pool.shares, q * s.pool.second / s.pool.shares))
  else (s, (0, 0))

/-- With the fee factor in the unit interval, the handler's swap of the first token preserves the
ledger's invariant, whether the swap is carried out or refused. -/
theorem trySwapFirst_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) :
    Sound T1 T2 L F (s.trySwapFirst r who a m).1 := by
  unfold trySwapFirst
  split_ifs with accept
  · exact swapFirst_sound hr0 hr1 h accept.1 accept.2.1
  · exact h

/-- With the fee factor in the unit interval, the handler's swap of the second token preserves
the ledger's invariant, whether the swap is carried out or refused. -/
theorem trySwapSecond_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : Sound T1 T2 L F s) :
    Sound T1 T2 L F (s.trySwapSecond r who b m).1 := by
  unfold trySwapSecond
  split_ifs with accept
  · exact swapSecond_sound hr0 hr1 h accept.1 accept.2.1
  · exact h

/-- The handler's deposit preserves the ledger's invariant, whether the deposit is carried out or
refused. -/
theorem tryAdd_sound (h : Sound T1 T2 L F s) : Sound T1 T2 L F (s.tryAdd who d).1 := by
  unfold tryAdd
  split_ifs with accept
  · exact add_sound h accept.1 accept.2.1 accept.2.2
  · exact h

/-- The handler's withdrawal preserves the ledger's invariant, whether the withdrawal is carried
out or refused. -/
theorem tryRemove_sound (h : Sound T1 T2 L F s) : Sound T1 T2 L F (s.tryRemove who q).1 := by
  unfold tryRemove
  split_ifs with accept
  · exact remove_sound h accept.1 accept.2.1 accept.2.2
  · exact h

/-- The stated minimum is honoured: a swap returns at least the minimum, or
changes nothing. This holds in every state, so whatever calls came before. -/
theorem trySwapFirst_minimum (r : ℚ) (s : Ledger k) (who : Fin k) (a m : ℚ) :
    m ≤ (s.trySwapFirst r who a m).2 ∨ (s.trySwapFirst r who a m).1 = s := by
  unfold trySwapFirst
  split_ifs with accept
  · exact Or.inl accept.2.2
  · exact Or.inr rfl

/-- A swap of the second token either pays at least the stated minimum or leaves the ledger
unchanged. -/
theorem trySwapSecond_minimum (r : ℚ) (s : Ledger k) (who : Fin k) (b m : ℚ) :
    m ≤ (s.trySwapSecond r who b m).2 ∨ (s.trySwapSecond r who b m).1 = s := by
  unfold trySwapSecond
  split_ifs with accept
  · exact Or.inl accept.2.2
  · exact Or.inr rfl

end Ledger

/-- The calls of the component. -/
inductive Request (k : ℕ) where
  | swapFirst (who : Fin k) (amount minimum : ℚ)
  | swapSecond (who : Fin k) (amount minimum : ℚ)
  | quoteFirst (amount : ℚ)
  | quoteSecond (amount : ℚ)
  | add (who : Fin k) (amount : ℚ)
  | remove (who : Fin k) (shares : ℚ)
  | reserves

abbrev api (k : ℕ) : Interface where
  Call := Request k
  Reply
    | .swapFirst _ _ _ => ℚ
    | .swapSecond _ _ _ => ℚ
    | .quoteFirst _ => ℚ
    | .quoteSecond _ => ℚ
    | .add _ _ => ℚ
    | .remove _ _ => ℚ × ℚ
    | .reserves => ℚ × ℚ × ℚ

/-- The handler. `r` is one minus the fee. -/
def handle (r : ℚ) (c : Request k) (s : Ledger k) : Ledger k × (api k).Reply c :=
  match c with
  | .swapFirst who a m => s.trySwapFirst r who a m
  | .swapSecond who b m => s.trySwapSecond r who b m
  | .quoteFirst a => (s, output r s.pool.first s.pool.second a)
  | .quoteSecond b => (s, output r s.pool.second s.pool.first b)
  | .add who d => s.tryAdd who d
  | .remove who q => s.tryRemove who q
  | .reserves => (s, (s.pool.first, s.pool.second, s.pool.shares))

noncomputable abbrev service (r : ℚ) (initial : Ledger k) : Service (api k) :=
  Service.deterministic initial (handle r)

/-- Every call preserves the invariant. -/
theorem handle_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : Request k) (s : Ledger k)
    (h : Sound T1 T2 L F s) : Sound T1 T2 L F (handle r c s).1 := by
  cases c with
  | swapFirst who a m => exact Ledger.trySwapFirst_sound hr0 hr1 h
  | swapSecond who b m => exact Ledger.trySwapSecond_sound hr0 hr1 h
  | quoteFirst a => exact h
  | quoteSecond b => exact h
  | add who d => exact Ledger.tryAdd_sound h
  | remove who q => exact Ledger.tryRemove_sound h
  | reserves => exact h

/-- A ledger with a valid pool and no negative balance is sound for its own
totals and its own product per share squared. -/
theorem sound_initial (initial : Ledger k) (valid : initial.pool.Valid)
    (holdings : ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i) :
    Sound (initial.pool.first + ∑ i, initial.first i)
      (initial.pool.second + ∑ i, initial.second i)
      (initial.pool.shares - ∑ i, initial.stake i) initial.pool.perShare initial :=
  ⟨valid, rfl, rfl, rfl, le_refl _, holdings⟩

/-- The invariant holds after every client program, however adaptive or randomised. -/
theorem every_client_sound (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (initial : Ledger k)
    (h0 : Sound T1 T2 L F initial) {X : Type} (client : Program (api k) X) :
    ∀ out ∈ (client.run (service r initial)).support, Sound T1 T2 L F out.1 := by
  refine Program.run_invariant (service r initial) (Sound T1 T2 L F) ?_ ?_ client
  · intro s hs
    have eq : s = initial := by simpa [service, Service.deterministic] using hs
    rw [eq]
    exact h0
  · intro c s hs out ho
    have eq : out = handle r c s := by simpa [service, Service.deterministic] using ho
    rw [eq]
    exact handle_sound hr0 hr1 c s hs

/-- The stated minimum of a swap is honoured by the handler in every state. -/
theorem swapFirst_minimum (r : ℚ) (s : Ledger k) (who : Fin k) (a m : ℚ) :
    m ≤ (handle r (.swapFirst who a m) s).2 ∨ (handle r (.swapFirst who a m) s).1 = s :=
  Ledger.trySwapFirst_minimum r s who a m

/-- Through the handler, a call to swap the second token either replies with at least the stated
minimum or leaves the ledger unchanged. -/
theorem swapSecond_minimum (r : ℚ) (s : Ledger k) (who : Fin k) (b m : ℚ) :
    m ≤ (handle r (.swapSecond who b m) s).2 ∨ (handle r (.swapSecond who b m) s).1 = s :=
  Ledger.trySwapSecond_minimum r s who b m

/-- While the number of shares is unchanged, the product of the reserves is at
least what it was. -/
theorem product_of_level {p0 : Pool} {s : Ledger k} (valid0 : p0.Valid)
    (h : Sound T1 T2 L p0.perShare s) (same : s.pool.shares = p0.shares) :
    p0.first * p0.second ≤ s.pool.first * s.pool.second := by
  have level : p0.first * p0.second / (p0.shares * p0.shares) ≤
      s.pool.first * s.pool.second / (s.pool.shares * s.pool.shares) := h.product
  rw [same] at level
  exact (div_le_div_iff_of_pos_right (mul_pos valid0.2.2 valid0.2.2)).mp level

/-- No free extraction: while the number of shares is unchanged, the pool cannot
end with less of one token and no more of the other. -/
theorem no_free_extraction {p0 : Pool} {s : Ledger k} (valid0 : p0.Valid)
    (h : Sound T1 T2 L p0.perShare s) (same : s.pool.shares = p0.shares) :
    ¬ (s.pool.first ≤ p0.first ∧ s.pool.second ≤ p0.second ∧
      (s.pool.first < p0.first ∨ s.pool.second < p0.second)) := by
  rintro ⟨hf, hs2, strict⟩
  have kept := product_of_level valid0 h same
  have y0 := valid0.2.1
  have x1 := h.pool.1
  rcases strict with lt | lt
  · have one := mul_le_mul_of_nonneg_left hs2 x1.le
    have two := mul_lt_mul_of_pos_right lt y0
    linarith
  · have one := mul_lt_mul_of_pos_left lt x1
    have two := mul_le_mul_of_nonneg_right hf y0.le
    linarith

/-- For every client program: after it runs, if the number of shares is what it
was, the pool has not lost one token without gaining the other. -/
theorem every_client_no_free_extraction (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (initial : Ledger k)
    (valid : initial.pool.Valid)
    (holdings : ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ 0 ≤ initial.stake i)
    {X : Type} (client : Program (api k) X) :
    ∀ out ∈ (client.run (service r initial)).support,
      out.1.pool.shares = initial.pool.shares →
      ¬ (out.1.pool.first ≤ initial.pool.first ∧ out.1.pool.second ≤ initial.pool.second ∧
        (out.1.pool.first < initial.pool.first ∨ out.1.pool.second < initial.pool.second)) :=
  fun out possible same =>
    no_free_extraction valid
      (every_client_sound hr0 hr1 initial (sound_initial initial valid holdings) client out
        possible) same

end Dovetail.Finance.MarketMaker
