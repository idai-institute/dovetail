import Dovetail.Protocol.Invariant
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! An automatically managed cash-reserve stablecoin: atomic funded minting,
par redemption, transfers, donations, and surplus-only withdrawals. Every
adaptive randomized client preserves backing and cash conservation. Cash is a
durable external numeraire asset; custody, execution, and its value are premises. -/
namespace Dovetail.Finance.Stablecoin.Reserve
open Dovetail.Protocol
open scoped BigOperators

def total {n : ℕ} (balances : Fin n → ℕ) : ℕ := ∑ i, balances i

theorem total_update {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (v : ℕ) :
    total (Function.update b i v) + b i = total b + v := by
  have updated := Finset.sum_update_of_mem (Finset.mem_univ i) b v
  have original := Finset.sum_update_of_mem (Finset.mem_univ i) b (b i)
  simp only [Function.update_eq_self] at original
  unfold total
  omega

theorem balance_le_total {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : b i ≤ total b :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

structure State (n : ℕ) where
  reserve : ℕ
  cash : Fin n → ℕ
  coins : Fin n → ℕ

def Solvent {n : ℕ} (s : State n) : Prop := total s.coins ≤ s.reserve
def CashConserved {n : ℕ} (budget : ℕ) (s : State n) : Prop := s.reserve + total s.cash = budget
def Valid {n : ℕ} (budget : ℕ) (s : State n) : Prop := Solvent s ∧ CashConserved budget s

/-- Calls denote authenticated account operations. An adversarial client may
schedule any accounts; the guarantee does not rely on honest holder choices. -/
inductive Request (n : ℕ) where
  | mint (who : Fin n) (amount : ℕ)
  | redeem (who : Fin n) (amount : ℕ)
  | transfer (sender receiver : Fin n) (amount : ℕ)
  | donate (who : Fin n) (amount : ℕ)
  | surplus (who : Fin n) (amount : ℕ)
  | restart
  deriving DecidableEq

abbrev api (n : ℕ) : Interface where
  Call := Request n
  Reply _ := Bool

def mint {n : ℕ} (s : State n) (i : Fin n) (q : ℕ) : State n × Bool :=
  if q ≤ s.cash i then
    (⟨s.reserve + q, Function.update s.cash i (s.cash i - q),
      Function.update s.coins i (s.coins i + q)⟩, true)
  else (s, false)

def redeem {n : ℕ} (s : State n) (i : Fin n) (q : ℕ) : State n × Bool :=
  if q ≤ s.coins i ∧ q ≤ s.reserve then
    (⟨s.reserve - q, Function.update s.cash i (s.cash i + q),
      Function.update s.coins i (s.coins i - q)⟩, true)
  else (s, false)

def transfer {n : ℕ} (s : State n) (i j : Fin n) (q : ℕ) : State n × Bool :=
  if q ≤ s.coins i then
    let debited := Function.update s.coins i (s.coins i - q)
    ({s with coins := Function.update debited j (debited j + q)}, true)
  else (s, false)

def donate {n : ℕ} (s : State n) (i : Fin n) (q : ℕ) : State n × Bool :=
  if q ≤ s.cash i then
    ({s with reserve := s.reserve + q, cash := Function.update s.cash i (s.cash i - q)}, true)
  else (s, false)

/-- No governance choice can withdraw cash backing outstanding claims. The
economic ownership of surplus is outside this solvency specification. -/
def surplus {n : ℕ} (s : State n) (i : Fin n) (q : ℕ) : State n × Bool :=
  if total s.coins + q ≤ s.reserve then
    ({s with reserve := s.reserve - q, cash := Function.update s.cash i (s.cash i + q)}, true)
  else (s, false)

def handle {n : ℕ} (c : Request n) (s : State n) : State n × Bool :=
  match c with
  | .mint i q => mint s i q
  | .redeem i q => redeem s i q
  | .transfer i j q => transfer s i j q
  | .donate i q => donate s i q
  | .surplus i q => surplus s i q
  | .restart => (s, true)

def initial {n : ℕ} (cash : Fin n → ℕ) : State n := ⟨0, cash, fun _ => 0⟩
noncomputable def service {n : ℕ} (cash : Fin n → ℕ) : Service (api n) :=
  Service.deterministic (initial cash) handle

theorem initial_valid {n : ℕ} (cash : Fin n → ℕ) : Valid (total cash) (initial cash) := by
  simp [Valid, Solvent, CashConserved, initial, total]

theorem mint_valid {n budget : ℕ} (s : State n) (h : Valid budget s) (i : Fin n) (q : ℕ) :
    Valid budget (mint s i q).1 := by
  unfold mint
  split
  · have hc := total_update s.cash i (s.cash i - q)
    have ht := total_update s.coins i (s.coins i + q)
    rcases h with ⟨hs, hb⟩
    dsimp [Valid, Solvent, CashConserved] at *
    omega
  · exact h

theorem redeem_valid {n budget : ℕ} (s : State n) (h : Valid budget s) (i : Fin n) (q : ℕ) :
    Valid budget (redeem s i q).1 := by
  unfold redeem
  split
  · have hc := total_update s.cash i (s.cash i + q)
    have ht := total_update s.coins i (s.coins i - q)
    rcases h with ⟨hs, hb⟩
    dsimp [Valid, Solvent, CashConserved] at *
    omega
  · exact h

theorem transfer_valid {n budget : ℕ} (s : State n) (h : Valid budget s)
    (i j : Fin n) (q : ℕ) : Valid budget (transfer s i j q).1 := by
  unfold transfer
  split
  · have hd := total_update s.coins i (s.coins i - q)
    have hc := total_update (Function.update s.coins i (s.coins i - q)) j
      (Function.update s.coins i (s.coins i - q) j + q)
    rcases h with ⟨hs, hb⟩
    dsimp [Valid, Solvent, CashConserved] at *
    omega
  · exact h

theorem donate_valid {n budget : ℕ} (s : State n) (h : Valid budget s) (i : Fin n) (q : ℕ) :
    Valid budget (donate s i q).1 := by
  unfold donate
  split
  · have hc := total_update s.cash i (s.cash i - q)
    rcases h with ⟨hs, hb⟩
    dsimp [Valid, Solvent, CashConserved] at *
    omega
  · exact h

theorem surplus_valid {n budget : ℕ} (s : State n) (h : Valid budget s) (i : Fin n) (q : ℕ) :
    Valid budget (surplus s i q).1 := by
  unfold surplus
  split
  · have hc := total_update s.cash i (s.cash i + q)
    rcases h with ⟨hs, hb⟩
    dsimp [Valid, Solvent, CashConserved] at *
    omega
  · exact h

theorem handle_valid {n budget : ℕ} (c : Request n) (s : State n) (h : Valid budget s) :
    Valid budget (handle c s).1 := by
  cases c with
  | mint i q => exact mint_valid s h i q
  | redeem i q => exact redeem_valid s h i q
  | transfer i j q => exact transfer_valid s h i j q
  | donate i q => exact donate_valid s h i q
  | surplus i q => exact surplus_valid s h i q
  | restart => exact h

/-- Stronger than following an honest script: all finite adaptive randomized
interaction trees, including transfers, retries, and malicious surplus requests. -/
theorem every_client_valid {n : ℕ} {X : Type} (cash : Fin n → ℕ)
    (client : Program (api n) X) :
    ∀ out ∈ (client.run (service cash)).support, Valid (total cash) out.1 := by
  apply Program.run_invariant (service cash) (Valid (total cash))
  · intro s hs
    have eq : s = initial cash := by simpa [service, Service.deterministic] using hs
    simpa [eq] using initial_valid cash
  · intro c s hs out ho
    have eq : out = handle c s := by simpa [service, Service.deterministic] using ho
    simpa [eq] using handle_valid c s hs

/-- No solvent holder is refused for lack of reserves, even in a complete run.
This is immediate settlement of a submitted request, not scheduler fairness. -/
theorem redemption_available {n : ℕ} (s : State n) (h : Solvent s) (i : Fin n) (q : ℕ)
    (owned : q ≤ s.coins i) :
    (redeem s i q).2 = true ∧ (redeem s i q).1.cash i = s.cash i + q ∧
    (redeem s i q).1.coins i = s.coins i - q := by
  have funds : q ≤ s.reserve := owned.trans ((balance_le_total s.coins i).trans h)
  simp [redeem, owned, funds]

theorem no_redemption_default {n : ℕ} {X : Type} (cash : Fin n → ℕ)
    (client : Program (api n) X) (out) (ho : out ∈ (client.run (service cash)).support)
    (i : Fin n) (q : ℕ) (owned : q ≤ out.1.coins i) :
    (redeem out.1 i q).2 = true ∧ (redeem out.1 i q).1.cash i = out.1.cash i + q := by
  have result := redemption_available out.1 (every_client_valid cash client out ho).1 i q owned
  exact ⟨result.1, result.2.1⟩

def runRequests {n : ℕ} (s : State n) (cs : List (Request n)) : State n :=
  cs.foldl (fun s c => (handle c s).1) s

theorem runRequests_valid {n budget : ℕ} (cs : List (Request n)) (s : State n)
    (h : Valid budget s) : Valid budget (runRequests s cs) := by
  induction cs generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih (handle c s).1 (handle_valid c s h)

/-- A concrete redemption script can drain all issued supply. Amounts are read
when each request is made, so transferred balances and any order are supported. -/
def drain {n : ℕ} : List (Fin n) → State n → State n
  | [], s => s
  | i :: rest, s => drain rest (redeem s i (s.coins i)).1

theorem drain_valid {n budget : ℕ} (order : List (Fin n)) (s : State n) (h : Valid budget s) :
    Valid budget (drain order s) := by
  induction order generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (redeem_valid s h i (s.coins i))

theorem drain_zero {n budget : ℕ} (order : List (Fin n)) (s : State n) (h : Valid budget s)
    (i : Fin n) (covered : i ∈ order ∨ s.coins i = 0) : (drain order s).coins i = 0 := by
  induction order generalizing s with
  | nil => simpa [drain] using covered
  | cons j rest ih =>
    have funds := (balance_le_total s.coins j).trans h.1
    apply ih _ (redeem_valid s h j (s.coins j))
    rcases covered with mem | zero
    · rcases List.mem_cons.mp mem with same | tail
      · subst j
        right
        simp [redeem, funds]
      · exact Or.inl tail
    · right
      by_cases same : i = j
      · subst j; simp [redeem, funds]
      · simp [redeem, funds, Function.update_of_ne same, zero]

theorem full_run_settles {n budget : ℕ} (order : List (Fin n)) (s : State n)
    (h : Valid budget s) (covers : ∀ i, i ∈ order) :
    total (drain order s).coins = 0 ∧ CashConserved budget (drain order s) := by
  exact ⟨Finset.sum_eq_zero (fun i _ => drain_zero order s h i (Or.inl (covers i))),
    (drain_valid order s h).2⟩

end Dovetail.Finance.Stablecoin.Reserve
