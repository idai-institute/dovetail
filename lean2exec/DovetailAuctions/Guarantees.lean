import DovetailAuctions.Core

/-! # Guarantees shown by `dovetail-auctions`

Each sentence the executable displays as "proved in Lean" is paired here with the
theorems that prove it. Names are written as checked literals (``` ``name ```), so
this module does not compile if a cited theorem is renamed or removed.
`AuditGuarantees` additionally checks that every cited name is a theorem and
depends only on the standard axioms.

`limit` entries are proved statements about what a mechanism does NOT achieve
(for example, a counterexample). They are shown as stated limits, not guarantees.

Scope of every entry: the theorems are about the Lean functions listed in
`DovetailAuctions.Core.executedFunctions`. The executable runs the C code that Lean
generates from those functions; the Lean-to-C compiler, the C compiler, the Lean
runtime, the interface and the operating system are not proved. -/

namespace DovetailAuctions

inductive GuaranteeKind where
  | proved
  | limit
  deriving DecidableEq, Repr, Inhabited

structure Guarantee where
  kind : GuaranteeKind := .proved
  text : String
  theorems : List Lean.Name
  deriving Repr, Inhabited

/-- The scope sentence printed under every list of guarantees. -/
def scopeNote : String :=
  "Proved for the Lean functions this program calls. Not proved: this interface, " ++
  "the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system."

open MechanismId in
def guarantees : MechanismId → List Guarantee
  | sealed => [
    { text := "Bidding your true value is a dominant strategy: no other report, including abstaining, gives you more."
      theorems := [``Dovetail.Examples.Auction.truthful_report_dominant] },
    { text := "A truthful bidder never ends with negative utility."
      theorems := [``Dovetail.Examples.Auction.truthful_report_ir] },
    { text := "The price is at most 3; with no admitted bids nothing is sold."
      theorems := [``Dovetail.Examples.Auction.price_bounded,
                   ``Dovetail.Examples.Auction.no_participants_no_sale] },
    { text := "Winner and price agree with the general second-price auction specification."
      theorems := [``Dovetail.Examples.Auction.winner_agreement,
                   ``Dovetail.Examples.Auction.price_agreement] },
    { text := "Crashes, aborted preparations and delays do not change the result: the recovered state equals three fault-free rounds over the same actions."
      theorems := [``DovetailAuctions.Core.sealedRun_auction,
                   ``Dovetail.Examples.Auction.Server.session_projects,
                   ``Dovetail.Examples.Auction.Server.interruptions_preserve,
                   ``Dovetail.Examples.Auction.Server.crash_preserves,
                   ``Dovetail.Examples.Auction.Server.recover_preserves,
                   ``Dovetail.Examples.Auction.Server.committed_survives_crash] },
    { text := "The ledger rebuilt from the durable log is consistent, and money is conserved: all balances total 12."
      theorems := [``DovetailAuctions.Core.sealedRun_conservation,
                   ``Dovetail.Examples.Auction.Server.replay_consistent,
                   ``Dovetail.Examples.Auction.Server.ledger_conservation] },
    { text := "Once a bid is admitted, no later message, retry or resubmission can change it; after settlement the state is final."
      theorems := [``Dovetail.Examples.Auction.admission_replay,
                   ``Dovetail.Examples.Auction.settlement_final] } ]
  | vickrey => [
    { text := "The fast implementation computes exactly the specified winner and critical price."
      theorems := [``DovetailAuctions.Core.vickrey_spec,
                   ``Dovetail.Examples.Vickrey.winner_eq_fold,
                   ``Dovetail.Examples.Vickrey.price_eq_fold] },
    { text := "Exactly one bidder receives the item, and it is the winner."
      theorems := [``Dovetail.Examples.Vickrey.allocated_iff_winner,
                   ``Dovetail.Examples.Vickrey.allocated_unique] },
    { text := "The winner's utility is its value minus the price; everyone else gets 0."
      theorems := [``Dovetail.Examples.Vickrey.utility_outcome] },
    { text := "Truthful bidding is a dominant strategy, and everyone bidding truthfully is a Nash equilibrium."
      theorems := [``Dovetail.Examples.Vickrey.dominant_truthful,
                   ``Dovetail.Examples.Vickrey.truthful_nash] } ]
  | procurement => [
    { text := "Reporting your true cost is a dominant strategy, including against abstaining."
      theorems := [``Dovetail.Examples.UseCases.Procurement.report_dominance,
                   ``Dovetail.Examples.UseCases.Procurement.dominant] },
    { text := "A truthful supplier never loses money."
      theorems := [``Dovetail.Examples.UseCases.Procurement.participation,
                   ``Dovetail.Examples.UseCases.Procurement.truthful_nonnegative] },
    { text := "The winner has the lowest reported cost."
      theorems := [``Dovetail.Examples.UseCases.Procurement.efficient] },
    { text := "The winner is paid its critical threshold: the lowest competing cost, or the buyer's maximum of 4."
      theorems := [``Dovetail.Examples.UseCases.Procurement.payment_threshold] },
    { text := "Money is conserved: the buyer and the suppliers always hold 4 in total."
      theorems := [``Dovetail.Examples.UseCases.Procurement.accounting_identity] } ]
  | sponsored => [
    { text := "Bidding your true value per click is a dominant strategy, including against abstaining."
      theorems := [``Dovetail.Examples.UseCases.SponsoredSearch.local_dominance,
                   ``Dovetail.Examples.UseCases.SponsoredSearch.dominant] },
    { text := "A truthful advertiser never ends with negative utility."
      theorems := [``Dovetail.Examples.UseCases.SponsoredSearch.participation] },
    { text := "Each slot goes to at most one advertiser, and the assignment maximises the total value of the clicks."
      theorems := [``Dovetail.Examples.UseCases.SponsoredSearch.feasible,
                   ``Dovetail.Examples.UseCases.SponsoredSearch.efficient] },
    { text := "Every charge is below 9, and money is conserved: wallets and platform always hold 24 in total."
      theorems := [``Dovetail.Examples.UseCases.SponsoredSearch.charge_bounded,
                   ``Dovetail.Examples.UseCases.SponsoredSearch.accounting_identity] },
    { kind := .limit
      text := "The generalized second-price rule (shown only for comparison) is not truthful: there are bids where shading pays."
      theorems := [``Dovetail.Examples.UseCases.SponsoredSearch.GSP_not_truthful] } ]
  | combinatorial => [
    { text := "Reporting your true value for every bundle is a dominant strategy."
      theorems := [``Dovetail.Mechanisms.Combinatorial.dominant,
                   ``Dovetail.Mechanisms.Combinatorial.dominant_truthful,
                   ``Dovetail.Mechanisms.Combinatorial.bundle_truthfulness] },
    { text := "A truthful bidder never ends with negative utility."
      theorems := [``Dovetail.Mechanisms.Combinatorial.participation,
                   ``Dovetail.Mechanisms.Combinatorial.individual_rationality] },
    { text := "The chosen assignment is one of the allowed assignments (the empty assignment is always allowed)."
      theorems := [``Dovetail.Mechanisms.Combinatorial.feasible,
                   ``Dovetail.Mechanisms.Combinatorial.allocation_feasible,
                   ``DovetailAuctions.Core.allowed_empty] },
    { text := "It maximises the total reported value among the allowed assignments."
      theorems := [``Dovetail.Mechanisms.Combinatorial.efficient,
                   ``Dovetail.Mechanisms.Combinatorial.allocation_efficient] },
    { text := "No bidder is paid, and no bidder pays more than its reported value for what it receives."
      theorems := [``Dovetail.Mechanisms.Combinatorial.no_subsidy,
                   ``Dovetail.Mechanisms.Combinatorial.charge_le_value] },
    { text := "Escrow: payments never exceed a bidder's deposit (the value bound), and deposits are fully accounted for."
      theorems := [``Dovetail.Mechanisms.Combinatorial.escrow_accounting_identity,
                   ``Dovetail.Mechanisms.Combinatorial.solvent] } ]
  | costSharing => [
    { text := "Reporting your true value is a dominant strategy, and no group can misreport so that a member gains while no member loses."
      theorems := [``Dovetail.Mechanisms.CostSharing.Rule.dominant,
                   ``Dovetail.Mechanisms.CostSharing.Rule.strategyproof,
                   ``Dovetail.Mechanisms.CostSharing.Rule.group_strategyproof] },
    { text := "A truthful participant never ends with negative utility."
      theorems := [``Dovetail.Mechanisms.CostSharing.Rule.participation,
                   ``Dovetail.Mechanisms.CostSharing.Rule.individually_rational] },
    { text := "Every served participant can afford its share, and the served group is the largest such group."
      theorems := [``Dovetail.Mechanisms.CostSharing.Rule.choose_affordable,
                   ``Dovetail.Mechanisms.CostSharing.Rule.greatest] },
    { text := "Participants who abstain are never served, and every payment is between 0 and the bid bound."
      theorems := [``Dovetail.Mechanisms.CostSharing.Rule.abstention_excluded,
                   ``Dovetail.Mechanisms.CostSharing.Rule.payment_bounded] },
    { text := "Payments cover exactly the cost of the resources the served group uses."
      theorems := [``DovetailAuctions.Core.costSharing_balance,
                   ``Dovetail.Mechanisms.CostSharing.Resources.payment_balance,
                   ``Dovetail.Mechanisms.CostSharing.Resources.budget_balance] },
    { text := "Escrow: deposits (the bid bound) and payments are fully accounted for."
      theorems := [``Dovetail.Mechanisms.CostSharing.Rule.escrow_accounting_identity] } ]
  | bandwidth => [
    { text := "Bidding the recommended 1 is a Nash equilibrium, and it is the only pure equilibrium."
      theorems := [``Dovetail.Examples.UseCases.BandwidthMarket.recommended_nash,
                   ``Dovetail.Examples.UseCases.BandwidthMarket.unique_pure_equilibrium] },
    { text := "Shares are never negative and never exceed the capacity; with any positive bid the whole unit is allocated."
      theorems := [``Dovetail.Examples.UseCases.BandwidthMarket.capacity,
                   ``Dovetail.Examples.UseCases.BandwidthMarket.no_negative_share] },
    { text := "Money is conserved: wallets and revenue always hold 4 in total."
      theorems := [``Dovetail.Examples.UseCases.BandwidthMarket.accounting_identity] },
    { text := "In the equilibrium each client gets utility 1/2."
      theorems := [``Dovetail.Examples.UseCases.BandwidthMarket.equilibrium_participation] },
    { kind := .limit
      text := "Escalating both bids to 2 gives the same shares and lower utility for both."
      theorems := [``Dovetail.Examples.UseCases.BandwidthMarket.bid_escalation_hurts] } ]
  | publicProject => [
    { text := "Reporting your true value is a dominant strategy, including against abstaining."
      theorems := [``Dovetail.Examples.UseCases.PublicProject.report_dominance,
                   ``Dovetail.Examples.UseCases.PublicProject.dominant] },
    { text := "A truthful resident never ends with negative utility."
      theorems := [``Dovetail.Examples.UseCases.PublicProject.participation] },
    { text := "The project is built exactly when building maximises total welfare (values minus the cost of 4)."
      theorems := [``Dovetail.Examples.UseCases.PublicProject.efficient] },
    { text := "Each charge is below 5, residents never pay more than the cost of 4 in total, and money is conserved (16 in total)."
      theorems := [``Dovetail.Examples.UseCases.PublicProject.charge_bounded,
                   ``Dovetail.Examples.UseCases.PublicProject.no_excess_tax,
                   ``Dovetail.Examples.UseCases.PublicProject.funded_accounting_identity] } ]
  | bilateral => [
    { text := "Reporting your true value is a dominant strategy for both buyer and seller."
      theorems := [``Dovetail.Examples.UseCases.BilateralTrade.local_dominance,
                   ``Dovetail.Examples.UseCases.BilateralTrade.dominant] },
    { text := "A truthful trader never ends with negative utility."
      theorems := [``Dovetail.Examples.UseCases.BilateralTrade.participation] },
    { text := "Trade happens only if both submit, the buyer bids at least 2 and the seller asks at most 2."
      theorems := [``Dovetail.Examples.UseCases.BilateralTrade.voluntary] },
    { text := "Money (4) and the item (1) are conserved."
      theorems := [``Dovetail.Examples.UseCases.BilateralTrade.accounting_identity] },
    { kind := .limit
      text := "Some mutually beneficial trades are missed, and a midpoint-price rule would be manipulable."
      theorems := [``Dovetail.Examples.UseCases.BilateralTrade.inefficient,
                   ``Dovetail.Examples.UseCases.BilateralTrade.midpoint_manipulable] } ]
  | postedPrice => [
    { text := "Accepting exactly when the trade is profitable for you is a dominant strategy."
      theorems := [``Dovetail.Examples.PostedPrice.dominant] },
    { text := "Following the recommendation never gives negative utility, and both following it is a Nash equilibrium."
      theorems := [``Dovetail.Examples.PostedPrice.individual_rational,
                   ``Dovetail.Examples.PostedPrice.truthful_nash] },
    { kind := .limit
      text := "At the fixed price of 2 some gains from trade are missed (buyer value 1, seller cost 0)."
      theorems := [``Dovetail.Examples.PostedPrice.gains_from_trade_missed] } ]

/-- Every cited theorem, for the audit. -/
def citedTheorems : List Lean.Name :=
  (MechanismId.all.flatMap fun m => (guarantees m).flatMap (·.theorems)).eraseDups

end DovetailAuctions
