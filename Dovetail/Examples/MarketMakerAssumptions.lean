import Dovetail.Examples.MarketMaker
import Dovetail.Protocol.Assumptions

/-! Deployment obligations for the market maker, as typed premises instead of prose.

A `Deployment` is what actually runs around the pool: the ledger at the start,
what a call does, which calls the port passes on for which principal, the price
at which the accounts value the first token, the calls that whoever orders
transactions runs before a trader's, and the valuation a lender uses for
collateral. There are two accounts, as in the ordering and composition results.

Six premises say that a deployment matches the model: the calls are those of
the handler that rounds against the caller, the ledger starts sound, the port
authenticates accounts, the pool starts in line with the external price,
nothing runs before the trader, and the lender's oracle never values the first
token above the external price. Six arguments state what follows and from which
premises:

* the invariant holds after every client program (conforming calls, sound start);
* no principal moves another account's balances (conforming calls, authentication);
* no client program gains at the external price (conforming calls, sound start,
  alignment);
* a trader loses at most its tolerance, whatever is run around its call
  (conforming calls only);
* a trader receives what it was quoted, or nothing (conforming calls, nothing
  run first);
* a borrower has no profitable sequence of swaps and loans (conforming calls,
  sound start, alignment, the oracle premise).

Four established boundaries show that the premises on authentication,
alignment, ordering and the oracle are not redundant. The deployments are
executable; the demo runs them. -/
namespace Dovetail.Examples.MarketMaker
open Finance.MarketMaker Protocol Verification
open scoped BigOperators
set_option maxRecDepth 16384

/-- The account a call acts for, if it acts for one. -/
def account : Request 2 → Option (Fin 2)
  | .swapFirst who _ _ => some who
  | .swapSecond who _ _ => some who
  | .quoteFirst _ => none
  | .quoteSecond _ => none
  | .add who _ => some who
  | .remove who _ => some who
  | .reserves => none

/-- A step of the borrower over a given handler and oracle: a swap through the
handler, or a loan of four fifths of the collateral's value at the oracle. -/
def borrowerStep (handler : (c : Request 2) → Ledger 2 → Ledger 2 × (api 2).Reply c)
    (oracle : Ledger 2 → ℚ) (s : Ledger 2) : Act → Ledger 2
  | .sellFirst a => (handler (.swapFirst 0 a 0) s).1
  | .sellSecond b => (handler (.swapSecond 0 b 0) s).1
  | .borrow c => s.tryLendRounded (4 / 5) oracle c

/-- What is deployed. -/
structure Deployment where
  /-- The ledger at the start. -/
  initial : Ledger 2
  /-- What a call does. -/
  handle : (c : Request 2) → Ledger 2 → Ledger 2 × (api 2).Reply c
  /-- Whether the port passes a call submitted by a principal on to the handler. -/
  forwards : Fin 2 → Request 2 → Bool
  /-- The price at which the accounts value the first token. -/
  price : ℚ
  /-- The calls that whoever orders transactions runs before a trader's call. -/
  front : List Move
  /-- The lender's valuation of the first token. -/
  oracle : Ledger 2 → ℚ

namespace Deployment

/-- The state after a list of calls. -/
def afterCalls (p : Deployment) (calls : List (Request 2)) (s : Ledger 2) : Ledger 2 :=
  calls.foldl (fun s c => (p.handle c s).1) s

/-- The state a trader's call meets. -/
def meets (p : Deployment) : Ledger 2 := p.afterCalls (p.front.map Move.request) p.initial

/-- What a trader's sale of the first token returns. -/
def received (p : Deployment) (amount minimum : ℚ) : ℚ :=
  (p.handle (.swapFirst 0 amount minimum) p.meets).2

/-- What the trader was quoted at the start. -/
def quoted (p : Deployment) (amount : ℚ) : ℚ := (p.handle (.quoteFirst amount) p.initial).2

/-- The state after a sequence of the borrower's swaps and loans. -/
def run (p : Deployment) (acts : List Act) (s : Ledger 2) : Ledger 2 :=
  acts.foldl (borrowerStep p.handle p.oracle) s

/-- The invariant, with the totals of the deployment's own starting ledger. -/
def Kept (p : Deployment) (s : Ledger 2) : Prop :=
  Sound (p.initial.pool.first + ∑ i, p.initial.first i)
    (p.initial.pool.second + ∑ i, p.initial.second i)
    (p.initial.pool.shares - ∑ i, p.initial.stake i) p.initial.pool.perShare s

noncomputable abbrev service (p : Deployment) : Service (api 2) :=
  Service.deterministic p.initial p.handle

end Deployment

/-- The deployment the model describes: the rounding handler on the reference
market, a port that checks the account, the pool in line with a price of one,
nothing run first, and an oracle fixed at that price. -/
def reference : Deployment where
  initial := slack.start
  handle := handleRounded slack.keep
  forwards := fun i c => decide (account c = none ∨ account c = some i)
  price := slack.price
  front := []
  oracle := fun _ => slack.price

/-- The same with a port that passes every call on. -/
def openPort : Deployment := { reference with forwards := fun _ _ => true }

/-- The same with the sandwich's first call run before the trader's. -/
def frontRun : Deployment := { reference with front := sandwich.1 }

/-- The same with a lender that reads the pool's own price. -/
def spotOracle : Deployment :=
  { reference with initial := bank, oracle := fun s => s.pool.second / s.pool.first }

/-- A call by one account leaves the other account's balances and shares alone. -/
theorem rounded_call_keeps (r : ℚ) (c : Request 2) (s : Ledger 2) (j : Fin 2)
    (foreign : account c ≠ some j) :
    (handleRounded r c s).1.first j = s.first j ∧
      (handleRounded r c s).1.second j = s.second j ∧
      (handleRounded r c s).1.stake j = s.stake j := by
  cases c with
  | swapFirst who a m =>
    have ne : j ≠ who := fun same => foreign (congrArg some same.symm)
    show (s.tryRoundedFirst r who a m).1.first j = s.first j ∧
      (s.tryRoundedFirst r who a m).1.second j = s.second j ∧
      (s.tryRoundedFirst r who a m).1.stake j = s.stake j
    unfold Ledger.tryRoundedFirst
    split_ifs with accept
    · exact ⟨credit_other ne _, credit_other ne _, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | swapSecond who b m =>
    have ne : j ≠ who := fun same => foreign (congrArg some same.symm)
    show (s.tryRoundedSecond r who b m).1.first j = s.first j ∧
      (s.tryRoundedSecond r who b m).1.second j = s.second j ∧
      (s.tryRoundedSecond r who b m).1.stake j = s.stake j
    unfold Ledger.tryRoundedSecond
    split_ifs with accept
    · exact ⟨credit_other ne _, credit_other ne _, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | quoteFirst a => exact ⟨rfl, rfl, rfl⟩
  | quoteSecond b => exact ⟨rfl, rfl, rfl⟩
  | add who d =>
    have ne : j ≠ who := fun same => foreign (congrArg some same.symm)
    show (s.tryRoundedAdd who d).1.first j = s.first j ∧
      (s.tryRoundedAdd who d).1.second j = s.second j ∧
      (s.tryRoundedAdd who d).1.stake j = s.stake j
    unfold Ledger.tryRoundedAdd
    split_ifs with accept
    · exact ⟨credit_other ne _, credit_other ne _, credit_other ne _⟩
    · exact ⟨rfl, rfl, rfl⟩
  | remove who q =>
    have ne : j ≠ who := fun same => foreign (congrArg some same.symm)
    show (s.tryRoundedRemove who q).1.first j = s.first j ∧
      (s.tryRoundedRemove who q).1.second j = s.second j ∧
      (s.tryRoundedRemove who q).1.stake j = s.stake j
    unfold Ledger.tryRoundedRemove
    split_ifs with accept
    · exact ⟨credit_other ne _, credit_other ne _, credit_other ne _⟩
    · exact ⟨rfl, rfl, rfl⟩
  | reserves => exact ⟨rfl, rfl, rfl⟩

/-- For any oracle, one step of the borrower against the rounding handler at the slack market's
fee is one step of the combined system with a loan-to-value ratio of four fifths under the
rounding handler. -/
theorem borrowerStep_rounded (oracle : Ledger 2 → ℚ) (s : Ledger 2) (act : Act) :
    borrowerStep (handleRounded slack.keep) oracle s act =
      (Venue.mk slack.keep (4 / 5) oracle).roundedStep s act := by
  cases act <;> rfl

/-- For any oracle, any sequence of the borrower's steps against the rounding handler at the
slack market's fee is the run of the combined system with a loan-to-value ratio of four fifths
under the rounding handler. -/
theorem borrowerRun_rounded (oracle : Ledger 2 → ℚ) (acts : List Act) (s : Ledger 2) :
    acts.foldl (borrowerStep (handleRounded slack.keep) oracle) s =
      (Venue.mk slack.keep (4 / 5) oracle).roundedRun acts s := by
  induction acts generalizing s with
  | nil => rfl
  | cons act rest ih =>
    show rest.foldl (borrowerStep (handleRounded slack.keep) oracle)
        (borrowerStep (handleRounded slack.keep) oracle s act) =
      (Venue.mk slack.keep (4 / 5) oracle).roundedRun rest
        ((Venue.mk slack.keep (4 / 5) oracle).roundedStep s act)
    rw [borrowerStep_rounded oracle s act]
    exact ih _

/-- Conforming calls and a sound start: the invariant after every client program. -/
theorem Deployment.client_kept (p : Deployment)
    (steps : ∀ c s, p.handle c s = handleRounded slack.keep c s)
    (genesis : p.initial.pool.Valid ∧
      ∀ i, 0 ≤ p.initial.first i ∧ 0 ≤ p.initial.second i ∧ p.initial.stake i = 0)
    {X : Type} (client : Program (api 2) X) :
    ∀ out ∈ (client.run p.service).support, p.Kept out.1 := by
  rcases p with ⟨initial, handler, forwards, price, front, oracle⟩
  change ∀ c s, handler c s = handleRounded slack.keep c s at steps
  change initial.pool.Valid ∧
    ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ initial.stake i = 0 at genesis
  have handlers : handler = handleRounded slack.keep := funext (fun c => funext (steps c))
  subst handlers
  exact every_client_rounded_sound slack_proper.keep_nonneg slack_proper.keep_le_one initial
    (sound_initial initial genesis.1
      (fun i => ⟨(genesis.2 i).1, (genesis.2 i).2.1, le_of_eq (genesis.2 i).2.2.symm⟩)) client

/-- Conforming calls and an authenticating port: a call passed on for one
principal leaves the other account alone. -/
theorem Deployment.others_untouched (p : Deployment)
    (steps : ∀ c s, p.handle c s = handleRounded slack.keep c s)
    (checked : ∀ i c, p.forwards i c = true → account c = none ∨ account c = some i)
    (i : Fin 2) (c : Request 2) (s : Ledger 2) (j : Fin 2) (sent : p.forwards i c = true)
    (other : j ≠ i) :
    (p.handle c s).1.first j = s.first j ∧ (p.handle c s).1.second j = s.second j ∧
      (p.handle c s).1.stake j = s.stake j := by
  have foreign : account c ≠ some j := by
    intro named
    rcases checked i c sent with nobody | own
    · rw [nobody] at named
      cases named
    · rw [own] at named
      exact other (Option.some.inj named).symm
  rw [steps c s]
  exact rounded_call_keeps slack.keep c s j foreign

/-- Conforming calls, a sound start and alignment: no client program gains at
the external price. -/
theorem Deployment.client_wealth (p : Deployment)
    (steps : ∀ c s, p.handle c s = handleRounded slack.keep c s)
    (genesis : p.initial.pool.Valid ∧
      ∀ i, 0 ≤ p.initial.first i ∧ 0 ≤ p.initial.second i ∧ p.initial.stake i = 0)
    (aligned : p.price * p.initial.pool.first = p.initial.pool.second)
    {X : Type} (client : Program (api 2) X) :
    ∀ out ∈ (client.run p.service).support,
      out.1.wealth p.price ≤ p.initial.wealth p.price := by
  rcases p with ⟨initial, handler, forwards, price, front, oracle⟩
  change ∀ c s, handler c s = handleRounded slack.keep c s at steps
  change initial.pool.Valid ∧
    ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ initial.stake i = 0 at genesis
  change price * initial.pool.first = initial.pool.second at aligned
  have handlers : handler = handleRounded slack.keep := funext (fun c => funext (steps c))
  subst handlers
  have noStake : ∑ i, initial.stake i = 0 :=
    Finset.sum_eq_zero (fun i _ => (genesis.2 i).2.2)
  have locked : ∑ i, initial.stake i ≤ initial.pool.shares := by
    rw [noStake]
    exact genesis.1.2.2.le
  exact every_client_rounded_wealth slack_proper.keep_nonneg slack_proper.keep_le_one initial
    genesis.1
    (fun i => ⟨(genesis.2 i).1, (genesis.2 i).2.1, le_of_eq (genesis.2 i).2.2.symm⟩)
    locked aligned client

/-- Conforming calls alone: a trader loses at most the gap between the value it
sells and its stated minimum, whatever is run before and after its call. -/
theorem Deployment.trader_floor (p : Deployment)
    (steps : ∀ c s, p.handle c s = handleRounded slack.keep c s)
    (amount minimum : ℚ) (front back : List Move) (gap : minimum ≤ p.price * amount) :
    worth p.price p.initial 0 - (p.price * amount - minimum) ≤
      worth p.price (p.afterCalls (back.map Move.request)
        (p.handle (.swapFirst 0 amount minimum)
          (p.afterCalls (front.map Move.request) p.initial)).1) 0 := by
  rcases p with ⟨initial, handler, forwards, price, quiet, oracle⟩
  change ∀ c s, handler c s = handleRounded slack.keep c s at steps
  change minimum ≤ price * amount at gap
  have handlers : handler = handleRounded slack.keep := funext (fun c => funext (steps c))
  subst handlers
  exact Market.rounded_trader_floor ⟨slack.keep, initial, amount, minimum, price⟩
    (front, back) gap

/-- Conforming calls and nothing run first: the trader receives what it was
quoted, or its call is refused and it receives nothing. -/
theorem Deployment.quote_or_nothing (p : Deployment)
    (steps : ∀ c s, p.handle c s = handleRounded slack.keep c s) (quiet : p.front = [])
    (amount minimum : ℚ) :
    p.received amount minimum = p.quoted amount ∨ p.received amount minimum = 0 := by
  rcases p with ⟨initial, handler, forwards, price, front, oracle⟩
  change ∀ c s, handler c s = handleRounded slack.keep c s at steps
  change front = [] at quiet
  have handlers : handler = handleRounded slack.keep := funext (fun c => funext (steps c))
  subst handlers
  subst quiet
  show (initial.tryRoundedFirst slack.keep 0 amount minimum).2 =
      floorOut slack.keep initial.pool.first initial.pool.second amount ∨
    (initial.tryRoundedFirst slack.keep 0 amount minimum).2 = 0
  unfold Ledger.tryRoundedFirst
  split_ifs with accept
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Conforming calls, a sound start, alignment and a cautious oracle: no
sequence of swaps and loans leaves the borrower better off at the external price. -/
theorem Deployment.borrower_bound (p : Deployment)
    (steps : ∀ c s, p.handle c s = handleRounded slack.keep c s)
    (genesis : p.initial.pool.Valid ∧
      ∀ i, 0 ≤ p.initial.first i ∧ 0 ≤ p.initial.second i ∧ p.initial.stake i = 0)
    (aligned : p.price * p.initial.pool.first = p.initial.pool.second)
    (cautious : ∀ s, p.oracle s ≤ p.price) (acts : List Act) :
    worth p.price (p.run acts p.initial) 0 ≤ worth p.price p.initial 0 := by
  rcases p with ⟨initial, handler, forwards, price, front, oracle⟩
  change ∀ c s, handler c s = handleRounded slack.keep c s at steps
  change initial.pool.Valid ∧
    ∀ i, 0 ≤ initial.first i ∧ 0 ≤ initial.second i ∧ initial.stake i = 0 at genesis
  change price * initial.pool.first = initial.pool.second at aligned
  change ∀ s, oracle s ≤ price at cautious
  have handlers : handler = handleRounded slack.keep := funext (fun c => funext (steps c))
  subst handlers
  have safe : (Venue.mk slack.keep (4 / 5) oracle).Safe initial price :=
    { keep_nonneg := slack_proper.keep_nonneg
      keep_le_one := slack_proper.keep_le_one
      ratio_nonneg := by
        show (0 : ℚ) ≤ 4 / 5
        norm_num
      ratio_le_one := by
        show (4 / 5 : ℚ) ≤ 1
        norm_num
      pool := genesis.1
      holdings := genesis.2
      aligned := aligned
      conservative := cautious }
  show worth price (acts.foldl (borrowerStep (handleRounded slack.keep) oracle) initial) 0 ≤
    worth price initial 0
  rw [borrowerRun_rounded oracle acts initial]
  exact Venue.rounded_attacker_bound _ initial price safe acts

/-- Without authentication a call submitted by anyone spends the trader's tokens. -/
theorem unauthenticated_call_spends :
    openPort.forwards 1 (.swapFirst 0 100 0) = true ∧
      (openPort.handle (.swapFirst 0 100 0) openPort.initial).1.first 0 <
        openPort.initial.first 0 := by
  decide +kernel

/-- A pool out of line with the external price pays whoever trades first: at a
price of two, selling the second token into the reference pool gains. -/
theorem misaligned_pool_pays :
    worth 2 slack.start 1 <
      worth 2 (roundedPlay slack.keep ([.swapSecond 1 100 0] : List (Request 2)) slack.start)
        1 := by
  decide +kernel

/-- With a call run first, the trader receives less than it was quoted. -/
theorem front_run_breaks_quote :
    0 < frontRun.received 100 0 ∧ frontRun.received 100 0 < frontRun.quoted 100 := by
  decide +kernel

/-- With a lender that reads the pool's own price, the borrower profits. -/
theorem spot_oracle_pays :
    worth 1 spotOracle.initial 0 < worth 1 (spotOracle.run attack spotOracle.initial) 0 := by
  decide +kernel

noncomputable section

def premises : List (Premise Deployment) := [
  ⟨"pool/conforming-atomic-calls",
    "Every call does exactly what the handler that rounds against the caller does, with a fee of three parts in a thousand, and runs to completion with no other call interleaved. This is conformance of the code that runs; it does not assume any of the safety or incentive conclusions.",
    fun p => ∀ c s, p.handle c s = handleRounded slack.keep c s⟩,
  ⟨"pool/sound-start",
    "At the start the pool has positive reserves and shares, neither account has a negative balance, and neither account holds shares: the shares belong to providers outside the two accounts.",
    fun p => p.initial.pool.Valid ∧
      ∀ i, 0 ≤ p.initial.first i ∧ 0 ≤ p.initial.second i ∧ p.initial.stake i = 0⟩,
  ⟨"port/authenticated-accounts",
    "The port passes a call on only if it acts for no account or for the account of the principal who submitted it. How a principal is authenticated is not modelled.",
    fun p => ∀ i c, p.forwards i c = true → account c = none ∨ account c = some i⟩,
  ⟨"price/pool-starts-in-line-with-the-external-price",
    "There is an external price at which the accounts value the first token, and at the start the pool's own price equals it. How that price forms, and whether it can itself be moved, is not modelled.",
    fun p => p.price * p.initial.pool.first = p.initial.pool.second⟩,
  ⟨"ordering/nothing-runs-before-the-trader",
    "Whoever orders transactions runs no call between the trader's quote and the trader's call. How ordering power is assigned is not modelled.",
    fun p => p.front = []⟩,
  ⟨"oracle/never-above-the-external-price",
    "In no state of the pool does the lender value the first token above the external price. An oracle fixed at that price satisfies this; the pool's own price does not.",
    fun p => ∀ s, p.oracle s ≤ p.price⟩]

def invariantArgument : Argument Deployment premises where
  name := "deployment/invariant-after-every-client-program"
  description := "After every client program, however adaptive or randomised, both tokens are conserved, shares are accounted for, the pool is valid, no balance is negative and the product per share squared has not fallen. Nothing is assumed about the port, the price, the ordering or the oracle."
  dependencies := ["pool/conforming-atomic-calls", "pool/sound-start"]
  known := by simp [premises]
  conclusion p := ∀ (X : Type) (client : Program (api 2) X),
    ∀ out ∈ (client.run p.service).support, p.Kept out.1
  proof p evidence := by
    have steps : ∀ c s, p.handle c s = handleRounded slack.keep c s :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have genesis : p.initial.pool.Valid ∧
        ∀ i, 0 ≤ p.initial.first i ∧ 0 ≤ p.initial.second i ∧ p.initial.stake i = 0 :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    exact fun _ client => p.client_kept steps genesis client

def custodyArgument : Argument Deployment premises where
  name := "deployment/no-principal-moves-another-account"
  description := "A call the port passes on for one principal leaves the other account's balances and shares exactly as they were."
  dependencies := ["pool/conforming-atomic-calls", "port/authenticated-accounts"]
  known := by simp [premises]
  conclusion p := ∀ (i : Fin 2) (c : Request 2) (s : Ledger 2) (j : Fin 2),
    p.forwards i c = true → j ≠ i →
      (p.handle c s).1.first j = s.first j ∧ (p.handle c s).1.second j = s.second j ∧
        (p.handle c s).1.stake j = s.stake j
  proof p evidence := by
    have steps : ∀ c s, p.handle c s = handleRounded slack.keep c s :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have checked : ∀ i c, p.forwards i c = true → account c = none ∨ account c = some i :=
      evidence (premises[2]) (by simp [premises]) (by simp [premises])
    exact fun i c s j sent other => p.others_untouched steps checked i c s j sent other

def alignedArgument : Argument Deployment premises where
  name := "deployment/no-client-program-gains-at-the-external-price"
  description := "After every client program the two accounts are together worth no more at the external price than at the start. Not trading is a best response against every program."
  dependencies := ["pool/conforming-atomic-calls", "pool/sound-start",
    "price/pool-starts-in-line-with-the-external-price"]
  known := by simp [premises]
  conclusion p := ∀ (X : Type) (client : Program (api 2) X),
    ∀ out ∈ (client.run p.service).support, out.1.wealth p.price ≤ p.initial.wealth p.price
  proof p evidence := by
    have steps : ∀ c s, p.handle c s = handleRounded slack.keep c s :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have genesis : p.initial.pool.Valid ∧
        ∀ i, 0 ≤ p.initial.first i ∧ 0 ≤ p.initial.second i ∧ p.initial.stake i = 0 :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have aligned : p.price * p.initial.pool.first = p.initial.pool.second :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    exact fun _ client => p.client_wealth steps genesis aligned client

def toleranceArgument : Argument Deployment premises where
  name := "deployment/trader-loses-at-most-its-tolerance"
  description := "Whatever swaps the other account runs before and after a trader's sale, the trader ends worth at least what it started with, less the gap between the value it sells at the external price and its stated minimum. No premise on ordering is needed."
  dependencies := ["pool/conforming-atomic-calls"]
  known := by simp [premises]
  conclusion p := ∀ (amount minimum : ℚ) (front back : List Move),
    minimum ≤ p.price * amount →
      worth p.price p.initial 0 - (p.price * amount - minimum) ≤
        worth p.price (p.afterCalls (back.map Move.request)
          (p.handle (.swapFirst 0 amount minimum)
            (p.afterCalls (front.map Move.request) p.initial)).1) 0
  proof p evidence := by
    have steps : ∀ c s, p.handle c s = handleRounded slack.keep c s :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    exact fun amount minimum front back gap =>
      p.trader_floor steps amount minimum front back gap

def quoteArgument : Argument Deployment premises where
  name := "deployment/trader-receives-its-quote-or-nothing"
  description := "A trader's sale returns exactly what it was quoted at the start, or is refused and returns nothing."
  dependencies := ["pool/conforming-atomic-calls", "ordering/nothing-runs-before-the-trader"]
  known := by simp [premises]
  conclusion p := ∀ amount minimum : ℚ,
    p.received amount minimum = p.quoted amount ∨ p.received amount minimum = 0
  proof p evidence := by
    have steps : ∀ c s, p.handle c s = handleRounded slack.keep c s :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have quiet : p.front = [] :=
      evidence (premises[4]) (by simp [premises]) (by simp [premises])
    exact fun amount minimum => p.quote_or_nothing steps quiet amount minimum

def lenderArgument : Argument Deployment premises where
  name := "deployment/borrower-has-no-profitable-sequence"
  description := "With a lender that lends four fifths of the collateral's value at its oracle, rounded down, no sequence of swaps and loans leaves the borrower worth more at the external price than at the start."
  dependencies := ["pool/conforming-atomic-calls", "pool/sound-start",
    "price/pool-starts-in-line-with-the-external-price",
    "oracle/never-above-the-external-price"]
  known := by simp [premises]
  conclusion p := ∀ acts : List Act,
    worth p.price (p.run acts p.initial) 0 ≤ worth p.price p.initial 0
  proof p evidence := by
    have steps : ∀ c s, p.handle c s = handleRounded slack.keep c s :=
      evidence (premises[0]) (by simp [premises]) (by simp [premises])
    have genesis : p.initial.pool.Valid ∧
        ∀ i, 0 ≤ p.initial.first i ∧ 0 ≤ p.initial.second i ∧ p.initial.stake i = 0 :=
      evidence (premises[1]) (by simp [premises]) (by simp [premises])
    have aligned : p.price * p.initial.pool.first = p.initial.pool.second :=
      evidence (premises[3]) (by simp [premises]) (by simp [premises])
    have cautious : ∀ s, p.oracle s ≤ p.price :=
      evidence (premises[5]) (by simp [premises]) (by simp [premises])
    exact fun acts => p.borrower_bound steps genesis aligned cautious acts

abbrev assurance : Assurance bundle where
  Subject := Deployment
  premises := premises
  established := [
    ⟨"boundary/an-unchecked-port-lets-anyone-spend-an-account",
      "On a deployment whose port passes every call on, a call submitted by the second principal sells the first account's tokens. The authentication premise is not redundant.",
      openPort.forwards 1 (.swapFirst 0 100 0) = true ∧
        (openPort.handle (.swapFirst 0 100 0) openPort.initial).1.first 0 <
          openPort.initial.first 0,
      unauthenticated_call_spends⟩,
    ⟨"boundary/a-pool-out-of-line-with-the-price-pays-the-first-trader",
      "With the external price at two and the reference pool at one, selling the second token into the pool leaves the seller worth more. The alignment premise is not redundant.",
      worth 2 slack.start 1 <
        worth 2 (roundedPlay slack.keep ([.swapSecond 1 100 0] : List (Request 2)) slack.start)
          1,
      misaligned_pool_pays⟩,
    ⟨"boundary/a-call-run-first-leaves-the-trader-less-than-its-quote",
      "With one sale run before the trader's, the trader's call is executed and returns less than it was quoted. The ordering premise is not redundant.",
      0 < frontRun.received 100 0 ∧ frontRun.received 100 0 < frontRun.quoted 100,
      front_run_breaks_quote⟩,
    ⟨"boundary/an-oracle-that-reads-the-pool-is-exploitable",
      "With a lender that values collateral at the pool's own price, the borrower moves the price, borrows, moves it back and ends worth more. The oracle premise is not redundant.",
      worth 1 spotOracle.initial 0 <
        worth 1 (spotOracle.run attack spotOracle.initial) 0,
      spot_oracle_pays⟩]
  arguments := [invariantArgument, custodyArgument, alignedArgument, toleranceArgument,
    quoteArgument, lenderArgument]
  unique_premises := by decide
  unique_established := by decide
  disjoint_names := by decide
  unique_arguments := by decide
  inhabited := by
    refine ⟨reference, ?_⟩
    intro premise member
    simp only [premises, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun _ _ => rfl
    · exact And.intro slack_proper.pool slack_proper.holdings
    · exact fun _ _ sent => of_decide_eq_true sent
    · exact slack_proper.aligned
    · rfl
    · exact fun _ => le_refl _
  certificateDependencies := []
  known_dependencies := by simp
  certify _ _ := certificate

def poolPackage : AssumptionPackage premises :=
  ⟨"conforming-pool",
    "The calls are those of the handler that rounds against the caller, and the ledger starts sound. Nothing is assumed about the port, the price, the ordering or the oracle.",
    ["pool/conforming-atomic-calls", "pool/sound-start"], by decide, by simp [premises]⟩

def portPackage : AssumptionPackage premises :=
  ⟨"authenticated-port", "The port passes a call on only for the account of whoever submitted it.",
    ["port/authenticated-accounts"], by decide, by simp [premises]⟩

def pricePackage : AssumptionPackage premises :=
  ⟨"external-price", "There is an external price and the pool starts in line with it.",
    ["price/pool-starts-in-line-with-the-external-price"], by decide, by simp [premises]⟩

def orderingPackage : AssumptionPackage premises :=
  ⟨"quiet-ordering", "Nothing is run between a trader's quote and its call.",
    ["ordering/nothing-runs-before-the-trader"], by decide, by simp [premises]⟩

def oraclePackage : AssumptionPackage premises :=
  ⟨"cautious-oracle", "The lender never values the first token above the external price.",
    ["oracle/never-above-the-external-price"], by decide, by simp [premises]⟩

def assumptionAudit : AssumptionAudit bundle :=
  ⟨assurance, [poolPackage, portPackage, pricePackage, orderingPackage, oraclePackage],
    by decide⟩

end
end Dovetail.Examples.MarketMaker
