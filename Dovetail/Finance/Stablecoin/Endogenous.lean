import Dovetail.Protocol.Invariant

/-! A demand-capped, uncollateralized issuance algorithm. Redemption auctions
sell newly issued equity to external buyers. Stability holds while those buyers
honor sufficient executable bids; demand shocks are allowed and can break it.
No external collateral is held, and no unconditional dollar guarantee is claimed. -/
namespace Dovetail.Finance.Stablecoin.Endogenous
open Dovetail.Protocol

structure State where
  claims : ℕ
  buyerBudget : ℕ
  equityIssued : ℕ
  paid : ℕ
  deriving DecidableEq

/-- The buying budget is outside the issuer, and is *not escrowed*. It means
executable dollar demand at the equity auction, not token market capitalization. -/
def Covered (s : State) : Prop := s.claims ≤ s.buyerBudget

inductive Request where
  | issue (amount : ℕ)
  | redeem (amount sharesPerDollar : ℕ)
  | demand (newBudget : ℕ)
  deriving DecidableEq

abbrev api : Interface where
  Call := Request
  Reply _ := Bool

/-- Issuance is capped by observed support. Redemption is delivery-versus-
payment: UST-like claims burn only when equity sells for the full cash amount.
The quoted shares-per-dollar can increase without bound. `demand` is an
unrestricted environment action; the protocol cannot reject a liquidity loss. -/
def handle (c : Request) (s : State) : State × Bool :=
  match c with
  | .issue q =>
      if s.claims + q ≤ s.buyerBudget then ({s with claims := s.claims + q}, true)
      else (s, false)
  | .redeem q shares =>
      if q ≤ s.claims ∧ q ≤ s.buyerBudget ∧ 0 < shares then
        (⟨s.claims - q, s.buyerBudget - q, s.equityIssued + q * shares, s.paid + q⟩, true)
      else (s, false)
  | .demand newBudget => ({s with buyerBudget := newBudget}, true)

def initial (support : ℕ) : State := ⟨0, support, 0, 0⟩
noncomputable abbrev service (support : ℕ) : Service api :=
  Service.deterministic (initial support) handle

/-- Precisely the external demand contract: a downward shock is tolerated only
up to the unused buying headroom. This is an assumption on the environment,
not a check that prevents a real market from changing its mind. -/
def Admissible (c : Request) (s : State) : Prop :=
  match c with
  | .demand newBudget => s.claims ≤ newBudget
  | _ => True

theorem handle_covered (c : Request) (s : State) (h : Covered s) (ha : Admissible c s) :
    Covered (handle c s).1 := by
  cases c with
  | issue q => simp only [handle]; split <;> simp_all [Covered]
  | redeem q shares =>
      simp only [handle]; split <;> simp_all [Covered]
  | demand newBudget => exact ha

def execute : List Request → State → State
  | [], s => s
  | c :: rest, s => execute rest (handle c s).1

def AdmissibleTrace : List Request → State → Prop
  | [], _ => True
  | c :: rest, s => Admissible c s ∧ AdmissibleTrace rest (handle c s).1

theorem execute_eq_foldl (cs : List Request) (s : State) :
    execute cs s = cs.foldl (fun s c => (handle c s).1) s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih _

theorem requests_run (support : ℕ) (cs : List Request) :
    (Program.requests cs).run (service support) = PMF.pure (execute cs (initial support), ()) := by
  change PMF.bind (PMF.pure (initial support)) _ = _
  rw [PMF.pure_bind, execute_eq_foldl]
  exact Program.eval_requests (I := api) (initial support) handle cs (initial support)

theorem trace_covered (cs : List Request) (s : State) (h : Covered s)
    (ha : AdmissibleTrace cs s) : Covered (execute cs s) := by
  induction cs generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih _ (handle_covered c s h ha.1) ha.2

theorem redemption_available (s : State) (h : Covered s) (q shares : ℕ)
    (owned : q ≤ s.claims) (quote : 0 < shares) :
    (handle (.redeem q shares) s).2 = true ∧
    (handle (.redeem q shares) s).1.paid = s.paid + q := by
  have funds : q ≤ s.buyerBudget := owned.trans h
  simp [handle, owned, funds, quote]

/-- Conditional no-default theorem, covering any finite schedule of issues,
redemptions and admissible demand shocks. It does not assume redemption stops. -/
theorem conditional_no_default (cs : List Request) (s : State) (h : Covered s)
    (ha : AdmissibleTrace cs s) (q shares : ℕ)
    (owned : q ≤ (execute cs s).claims) (quote : 0 < shares) :
    (handle (.redeem q shares) (execute cs s)).2 = true ∧
    (handle (.redeem q shares) (execute cs s)).1.paid = (execute cs s).paid + q :=
  redemption_available _ (trace_covered cs s h ha) q shares owned quote

theorem complete_run (s : State) (h : Covered s) (shares : ℕ) (quote : 0 < shares) :
    (handle (.redeem s.claims shares) s).1.claims = 0 ∧
    (handle (.redeem s.claims shares) s).1.paid = s.paid + s.claims := by
  change s.claims ≤ s.buyerBudget at h
  simp [handle, h, quote]

/-- Unrestricted demand can vanish after otherwise legitimate capped issuance.
Refusing to burn the holder's coins avoids a bad swap but is still a redemption
default; a circuit breaker is not counted as successful peg maintenance. -/
theorem zero_demand_breaks_guarantee :
    let s := execute [.issue 1, .demand 0] (initial 1)
    s.claims = 1 ∧ ¬ Covered s ∧ (handle (.redeem 1 1) s).2 = false := by
  norm_num [execute, handle, initial, Covered]

/-- At zero demand there is no nonzero fixed-dollar coin with this coverage
guarantee. Reducing the supply to zero would cancel claims, not repay them. -/
theorem zero_demand_forces_zero {s : State} (covered : Covered s) (zero : s.buyerBudget = 0) :
    s.claims = 0 := by unfold Covered at covered; omega

end Dovetail.Finance.Stablecoin.Endogenous
