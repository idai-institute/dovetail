import Dovetail.Examples.AuctionEnvironment
import Dovetail.Examples.AuctionMechanismBridge
import Dovetail.Examples.Vickrey
import Dovetail.Examples.UseCases.ProcurementCore
import Dovetail.Examples.UseCases.SponsoredSearchCore
import Dovetail.Examples.UseCases.BandwidthMarket
import Dovetail.Examples.UseCases.BilateralTrade
import Dovetail.Examples.UseCases.PublicProjectCore
import Dovetail.Examples.PostedPrice
import Dovetail.Mechanisms.Combinatorial.Scenarios
import Dovetail.Mechanisms.CostSharing.Scenarios

/-! # Verified core of `dovetail-auctions`

Every result the executable reports is computed here, by calling the Dovetail
functions that the cited theorems are about (see `DovetailAuctions.Guarantees`).
This module adds no algorithm. Each entry point is a direct call or a short
composition of Dovetail functions, and where a composition is used a bridge
theorem below states that the cited Dovetail theorem applies to exactly what is
run. The interface (`Main`, `DovetailAuctions.Cli`) only parses inputs, calls these
functions and prints the results.

`executedFunctions` lists the entry points. `AuditGuarantees` walks the compiled
code reachable from them and rejects external implementations outside the Lean
core runtime. -/

open scoped BigOperators

namespace DovetailAuctions

/-- The ten mechanisms offered by the executable (plan section 3). -/
inductive MechanismId where
  | sealed | vickrey | procurement | sponsored | combinatorial
  | costSharing | bandwidth | publicProject | bilateral | postedPrice
  deriving DecidableEq, Repr, Inhabited

namespace MechanismId

def all : List MechanismId :=
  [sealed, vickrey, procurement, sponsored, combinatorial,
   costSharing, bandwidth, publicProject, bilateral, postedPrice]

/-- The command-line identifier. -/
def key : MechanismId → String
  | sealed => "sealed" | vickrey => "vickrey" | procurement => "procurement"
  | sponsored => "sponsored" | combinatorial => "combinatorial"
  | costSharing => "cost-sharing" | bandwidth => "bandwidth"
  | publicProject => "public-project" | bilateral => "bilateral"
  | postedPrice => "posted-price"

def ofKey? (s : String) : Option MechanismId := all.find? (·.key == s)

theorem ofKey?_key (m : MechanismId) : ofKey? m.key = some m := by
  cases m <;> rfl

end MechanismId

namespace Core

/-! ## Sealed-bid second-price auction on the crash-recovering server -/

section Sealed
open Dovetail.Examples.Auction

/-- What the server holds after the session: the command sequence it executed and
the snapshot rebuilt from its durable log after a final crash and recovery. -/
structure SealedRun where
  commands : List Server.Command
  snapshot : Server.Snapshot

/-- Run the three-round session with the given faults and bidder actions, crash the
server, recover it, and rebuild the snapshot from the durable log. -/
def sealedRun (faults : Fin 3 → List Server.Interruption)
    (actions : Fin 3 → Player → Action) : SealedRun :=
  let commands := Server.session faults actions
  let recovered := Server.recover (Server.crash (Server.run Server.initial commands))
  ⟨commands, Server.replay recovered.durable⟩

/-- The admitted reports, as rebuilt from the durable log. -/
def sealedReports (r : SealedRun) : Reports := reports r.snapshot.auction
def sealedWinner (r : SealedRun) : Option Player := chooseWinner (sealedReports r)
def sealedPrice (r : SealedRun) : ℕ := price (sealedReports r)

/-- Bridge: the state the executable reads equals three ideal auction rounds over the
given actions, whatever the faults (`session_projects`, `crash_preserves`,
`recover_preserves`). -/
theorem sealedRun_auction (faults : Fin 3 → List Server.Interruption)
    (actions : Fin 3 → Player → Action) :
    (sealedRun faults actions).snapshot.auction =
      transition (transition (transition initial true (actions 0)) true (actions 1)) true
        (actions 2) := by
  show Server.project (Server.recover (Server.crash _)) = _
  rw [Server.recover_preserves, Server.crash_preserves, Server.session_projects]

/-- Bridge: the ledger the executable prints conserves the 12 units of money
(`ledger_conservation` applied to the recovered server). -/
theorem sealedRun_conservation (faults : Fin 3 → List Server.Interruption)
    (actions : Fin 3 → Player → Action) :
    (sealedRun faults actions).snapshot.ledger.seller +
      ∑ i, (sealedRun faults actions).snapshot.ledger.bidder i = 12 :=
  Server.ledger_conservation
    (Server.recover (Server.crash (Server.run Server.initial (Server.session faults actions))))

end Sealed

/-! ## Fixed-size mechanisms: direct calls -/

section Fixed

/-- Vickrey auction: the fast fold implementation (equal to the specification by
`winner_eq_fold` and `price_eq_fold`). -/
def vickrey (b : Dovetail.Examples.Vickrey.Bids) : Fin 4 × ℕ :=
  (Dovetail.Examples.Vickrey.foldWinner b, Dovetail.Examples.Vickrey.foldPrice b)

/-- The executed Vickrey function returns exactly the specified winner and critical price. -/
theorem vickrey_spec (b : Dovetail.Examples.Vickrey.Bids) :
    vickrey b = (Dovetail.Examples.Vickrey.winner b, Dovetail.Examples.Vickrey.price b) := by
  simp [vickrey, Dovetail.Examples.Vickrey.winner_eq_fold, Dovetail.Examples.Vickrey.price_eq_fold]

def procurement (r : Dovetail.Examples.UseCases.Procurement.Reports) :
    Dovetail.Examples.UseCases.Procurement.Outcome :=
  Dovetail.Examples.UseCases.Procurement.settle r

def sponsored (r : Dovetail.Examples.UseCases.SponsoredSearch.Reports) :
    Dovetail.Examples.UseCases.SponsoredSearch.Outcome :=
  Dovetail.Examples.UseCases.SponsoredSearch.settle r

/-- The generalized second-price charges for the same bids, for comparison only
(`GSP_not_truthful`). Abstention counts as a zero bid, as in `settle`. -/
def sponsoredGsp (r : Dovetail.Examples.UseCases.SponsoredSearch.Reports)
    (i : Dovetail.Examples.UseCases.SponsoredSearch.Player) : ℕ :=
  Dovetail.Examples.UseCases.SponsoredSearch.gspCharge (fun j => (r j).getD 0) i

def bandwidth (r : Dovetail.Examples.UseCases.BandwidthMarket.Player →
    Option Dovetail.Examples.UseCases.BandwidthMarket.Bid) :
    Dovetail.Examples.UseCases.BandwidthMarket.Bids :=
  Dovetail.Examples.UseCases.BandwidthMarket.settle r

def publicProject (r : Dovetail.Examples.UseCases.PublicProject.Reports) :
    Dovetail.Examples.UseCases.PublicProject.Outcome :=
  Dovetail.Examples.UseCases.PublicProject.settle r

def bilateral (r : Dovetail.Examples.UseCases.BilateralTrade.Reports) : Bool :=
  Dovetail.Examples.UseCases.BilateralTrade.trade r

/-- Posted price: the recommended accept/reject choices for a buyer value and a
seller cost, and the resulting utilities. -/
def postedPrice (value cost : Fin 5) : Dovetail.Examples.PostedPrice.Choices :=
  Dovetail.Examples.PostedPrice.truthful value cost

end Fixed

/-! ## Combinatorial VCG (any number of bidders and items) -/

section Combinatorial
open Dovetail.Mechanisms.Combinatorial

/-- The allowed-assignment predicate used by the executable. The empty assignment
is always allowed, because `allocation_feasible` assumes it (the menu falls back to
it). `allowedList = none` allows every assignment. -/
def allowed {n m : ℕ} (allowedList : Option (List (Assignment n m))) (a : Assignment n m) : Bool :=
  match allowedList with
  | none => true
  | some list => decide (a = emptyAssignment n m) || list.any (fun b => decide (a = b))

/-- The empty assignment is always allowed, whatever list of allowed assignments is supplied. -/
theorem allowed_empty {n m : ℕ} (allowedList : Option (List (Assignment n m))) :
    allowed allowedList (emptyAssignment n m) = true := by
  cases allowedList <;> simp [allowed]

def combinatorial {n m bound : ℕ} (allowedList : Option (List (Assignment n m)))
    (r : Submitted n m bound) : Result n m bound :=
  settle (fullMenu n m (allowed allowedList)) r

/-- Reported welfare of an assignment, as maximised by `allocate`. -/
def combinatorialWelfare {n m bound : ℕ} (r : Submitted n m bound) (a : Assignment n m) : ℚ :=
  ∑ i, reported r i a

end Combinatorial

/-! ## Cost sharing (any number of participants and resources) -/

section CostSharing
open Dovetail.Mechanisms.CostSharing

/-- Resources with natural-number costs; nonnegativity holds by construction. -/
def resourcesOfNat {n m : ℕ} (needs : Fin n → Fin m → Bool) (cost : Fin m → ℕ) :
    Resources n m :=
  ⟨needs, fun r => (cost r : ℚ), fun r => Nat.cast_nonneg (cost r)⟩

structure CostSharingResult (n : ℕ) where
  served : Participants n
  payments : Fin n → ℚ
  totalCost : ℚ

def costSharing {n m bound : ℕ} (D : Resources n m) (r : Submitted n bound) :
    CostSharingResult n :=
  let served := D.rule.choose (reported r)
  ⟨served, D.rule.payment served, D.totalCost served⟩

/-- Bridge: the printed payments add up to the printed total cost
(`payment_balance`). -/
theorem costSharing_balance {n m bound : ℕ} (D : Resources n m) (r : Submitted n bound) :
    (∑ i, (costSharing D r).payments i) = (costSharing D r).totalCost :=
  D.payment_balance _

end CostSharing

/-! ## Entry points for the compiled-code audit -/

/-- The functions through which the executable computes the results of mechanism `m`.
The interface may call only these (and the Dovetail accounting functions they return
values for) to compute results. `AuditGuarantees` checks that every theorem cited
for `m` is a statement about these functions. -/
def executedFunctionsOf : MechanismId → List Lean.Name
  | .sealed => [``sealedRun, ``sealedReports, ``sealedWinner, ``sealedPrice]
  | .vickrey => [``vickrey]
  | .procurement => [``procurement, ``Dovetail.Examples.UseCases.Procurement.buyer,
      ``Dovetail.Examples.UseCases.Procurement.supplier]
  | .sponsored => [``sponsored, ``sponsoredGsp, ``Dovetail.Examples.UseCases.SponsoredSearch.wallet,
      ``Dovetail.Examples.UseCases.SponsoredSearch.platform]
  | .combinatorial => [``combinatorial, ``combinatorialWelfare, ``Dovetail.Mechanisms.Combinatorial.bundle,
      ``Dovetail.Mechanisms.Combinatorial.Scenarios.reports,
      ``Dovetail.Mechanisms.Combinatorial.Scenarios.menu]
  | .costSharing => [``costSharing, ``resourcesOfNat,
      ``Dovetail.Mechanisms.CostSharing.Scenarios.infrastructure,
      ``Dovetail.Mechanisms.CostSharing.Scenarios.reports,
      ``Dovetail.Mechanisms.CostSharing.Scenarios.subscription]
  | .bandwidth => [``bandwidth, ``Dovetail.Examples.UseCases.BandwidthMarket.share,
      ``Dovetail.Examples.UseCases.BandwidthMarket.wallet,
      ``Dovetail.Examples.UseCases.BandwidthMarket.demand,
      ``Dovetail.Examples.UseCases.BandwidthMarket.payoff]
  | .publicProject => [``publicProject, ``Dovetail.Examples.UseCases.PublicProject.residents,
      ``Dovetail.Examples.UseCases.PublicProject.subsidy,
      ``Dovetail.Examples.UseCases.PublicProject.sponsor,
      ``Dovetail.Examples.UseCases.PublicProject.operator]
  | .bilateral => [``bilateral, ``Dovetail.Examples.UseCases.BilateralTrade.buyerMoney,
      ``Dovetail.Examples.UseCases.BilateralTrade.sellerMoney,
      ``Dovetail.Examples.UseCases.BilateralTrade.buyerItem,
      ``Dovetail.Examples.UseCases.BilateralTrade.sellerItem]
  | .postedPrice => [``postedPrice, ``Dovetail.Examples.PostedPrice.utility]

/-- Every function through which the executable computes a mechanism result: the
entry points of the compiled-code audit. -/
def executedFunctions : List Lean.Name :=
  MechanismId.all.flatMap executedFunctionsOf

end Core
end DovetailAuctions
