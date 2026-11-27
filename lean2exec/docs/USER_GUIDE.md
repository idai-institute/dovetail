# dovetail-auctions user guide

`dovetail-auctions` is a terminal program for Linux x86-64. It runs ten auction and
market mechanisms whose rules are proved in Lean, in the Dovetail library.

**What is proved, and what is not.** Every mechanism result the program prints
(winners, allocations, prices, payments, balances, choices) is computed by the Lean
functions that the Dovetail theorems are about. After each result, the program
lists the guarantees with the names of the theorems that prove them.

The following parts are not proved:
- the menus, input parsing and printing of this program, including a few values it
  derives from the proved results for display: sums such as "(total 12)", the
  "Trade / No trade" line of `posted-price`, and the consistency check printed
  after each result;
- the Lean-to-C compiler and the C compiler;
- the Lean runtime;
- the operating system.

The examples in this guide are run by `tests/test_user_guide.py` against the program,
so the outputs shown here are the program's actual outputs.

Contents:
- [Getting the program](#getting-the-program)
- [Using the program](#using-the-program)
- [The mechanisms](#the-mechanisms)
- [Web interface (unverified)](#web-interface-unverified)
- [Checking which program you have](#checking-which-program-you-have)
- [Limits](#limits)

## Getting the program

**Download (Linux x86-64).** No release is published yet: until then, build the
program yourself (below). Each release will publish the binary `dovetail-auctions`
with a signed list of hashes. After downloading, check the signature and the hash as
described in `docs/VERIFICATION.md` (section "Checking a downloaded executable"), then:

```sh
chmod +x dovetail-auctions
```

The program depends only on the system C library (glibc).

**Build it yourself.** The build is reproducible: the same sources and toolchain give
the same executable, byte for byte. Install [elan](https://github.com/leanprover/elan),
clone the repository, then:

```sh
lake exe cache get     # in the repository root; optional: prebuilt Mathlib, much faster
cd lean2exec
lake build             # builds the program and runs the guarantee audit
.lake/build/bin/dovetail-auctions --version
```

Building the program (`lake build`, or `lake build dovetail-auctions` alone) always
runs the audit `AuditGuarantees` first. The build fails in any of these cases:
- a theorem the program cites uses `sorry` or an axiom other than `propext`,
  `Classical.choice` and `Quot.sound`, or the code the program runs does;
- a cited theorem is not a statement about code its mechanism runs;
- the compiled program reaches code implemented outside Lean's core libraries,
  or a module named as part of Lean's core does not come from the Lean toolchain;
- the program reaches Dovetail code other than through its verified core.

The official verified build (`lake build verified`) rebuilds a signed release from
source and checks every stage against its signed manifest. It and the independent
release check (`scripts/verify_release.sh`) are described in `docs/VERIFICATION.md`.

**Desktop launcher.** To start the program by double-clicking:
1. Put the binary on your `PATH`, for example in `~/.local/bin`.
2. Copy `packaging/dovetail-auctions.desktop` to `~/.local/share/applications/`.

The launcher opens a terminal in interactive mode.

## Using the program

**Interactive mode.** Run `dovetail-auctions` without arguments. It shows a menu of
the ten mechanisms. You then see the chosen mechanism's rules, pick offline or online
mode, and answer one question per input. Press Enter to accept the value shown in
brackets.

**Command line.**

```console
$ dovetail-auctions --help
dovetail-auctions 0.1.0: run auction and market mechanisms whose rules are proved in Lean.

Usage:
  dovetail-auctions                            interactive mode: choose a mechanism and enter its inputs
  dovetail-auctions list                       list the mechanisms
  dovetail-auctions info <mechanism>           rules, inputs, example and guarantees
  dovetail-auctions guarantees [<mechanism>]   the proved guarantees and theorem names
  dovetail-auctions run <mechanism> [options] [inputs]
  dovetail-auctions provenance [--json]        release, Lean toolchain and this file's SHA-256
                                               (a convenience, not a security check)
  dovetail-auctions --help | --version

Run options:
  --name TEXT              a label shown with the result
  --mode offline|online    online is not available yet and runs offline (default: offline)
  --json                   machine-readable output
  --input FILE             inputs as a JSON object (flags override its keys)

Inputs depend on the mechanism; see `dovetail-auctions info <mechanism>`.
Exit status: 0 success, 2 invalid usage or input, 1 internal consistency check failed.
```

```console
$ dovetail-auctions list
sealed          second-price auction run on a durable server with faults, crash and recovery
vickrey         single-item auction at the critical price
procurement     reverse second-price auction: the cheapest supplier wins
sponsored       ad-slot auction: top slot 2 clicks, second slot 1 click
combinatorial   bundle auction with Clarke-pivot payments, any size
cost-sharing    who is served and how the cost of shared resources is split
bandwidth       proportional-share market for one bandwidth unit
public-project  decide whether to build a shared project and who pays
bilateral       one buyer, one seller, fixed price
posted-price    accept or reject a posted price
```

`info <mechanism>` prints the rules, inputs, an example and the guarantees.
`guarantees` prints the guarantees of every mechanism.

**Writing inputs.**
- Lists are comma-separated: `--bids 3,2,0,0`. Spaces after the commas and
  surrounding brackets are also accepted: `[3, 2, 0, 0]`. On the command line, a
  list with spaces or brackets must be quoted, so that it stays one argument:
  `--bids "3, 2, 0, 0"`. In interactive mode, type the list as it is.
- `-` means the participant abstains, where the mechanism allows it.
- Every value is checked against the range the theorems cover. A value outside it is
  rejected; it is never clamped.
- `--input FILE` reads the inputs from a JSON object with the same names: for example
  `{"bids": [3, 2, 0, null]}`, where `null` means abstain. Flags given on the command
  line override the file. Unknown names are rejected.

**Options.**
- `--name TEXT` adds a label to the result.
- `--json` prints the result, the guarantees and the scope as JSON. Rational numbers
  are strings such as `"1/2"`.
- `--mode offline|online`. Offline means one person enters every participant's input;
  in this demonstration, the host sees all bids. Online mode, which will connect
  several participants, is not available yet: `--mode online` prints a notice on
  standard error and runs offline.

```console
$ dovetail-auctions run vickrey --bids 3,2,0,0 --name "Demo" --mode online 2>&1
online mode is not available in this version; running offline
Demo · Vickrey auction (4 bidders, bids 0–3) · offline
Bids: 3, 2, 0, 0
Winner: bidder 0 · price 2 (critical price)
...
```

The start of the `--json` form of a run. The order of the keys is not
significant:

```console
$ dovetail-auctions run vickrey --bids 3,2,0,0 --json
{"title": "Vickrey auction (4 bidders, bids 0–3)",
 "result": {"winner": 0, "price": 2, "bids": [3, 2, 0, 0]},
 "requested_mode": "offline",
...
```

**Exit status.** 0 success; 2 invalid usage or input (the message says what is
wrong); 1 an internal consistency check failed. The check compares the printed
numbers against a proved fact, such as a money total. It should never fail; if it
does, please report it.

```console
$ dovetail-auctions run vickrey --bids "[2, 3, 0, 0]"
Vickrey auction (4 bidders, bids 0–3) · offline
Bids: 2, 3, 0, 0
Winner: bidder 1 · price 2 (critical price)
...
```

Error messages name the participant whose input is wrong. A list split by
unquoted spaces gets a hint:

```console
$ dovetail-auctions run vickrey --bids 2, 3, 0, 0 2>&1
error: unexpected argument '3,'
hint: each input is one argument after its option name, for example --bids 2,3,0,0; a list with spaces must be quoted: --bids "2, 3, 0, 0" (see dovetail-auctions info vickrey)
[exit status 2]
```

```console
$ dovetail-auctions run vickrey --bids 4,0,0,0 2>&1
error: bid of bidder 0: 4 is out of range (allowed: 0 to 3)
[exit status 2]
```

## The mechanisms

Each section gives the rules, the inputs, examples with the program's output (up to
the guarantees), and the guarantees. "Proved limits" are proved statements about what
a mechanism does *not* achieve; they are shown so that the guarantees are not
over-read.

### sealed: sealed-bid second-price auction on a crash-recovering server

**Rules.**
- Four bidders each start with 3 units of money. The highest admitted bid wins (ties:
  lowest bidder number) and pays the second-highest bid.
- The auction runs on a modelled server with a durable log, in three rounds. Bids are
  admitted in rounds 1 and 2; round 3 closes and settles the auction. Once a bid is
  admitted, later messages cannot change it.
- Faults can be injected in any round:
  - `crash`, `recover` and `delay`;
  - an aborted prepare, which is a request that is prepared but never committed.
- At the end the server crashes and recovers, and the result is rebuilt from its
  durable log.

**Inputs.**
- `--bids B0,B1,B2,B3`: bids 0–3, or `-` to abstain. Every bidder acts in round 1.
- `--faults F,...`: faults in round 1.
- `--input FILE`: the full form, with up to three rounds:
  - `{"rounds": [{"actions": [...], "faults": [...]}, ...]}`.
  - An action is `"submit R B"` (request id 0–1, bid 0–3), `"abstain"`, `"abort"`,
    `"malformed"`, `"silence"` or `null` (silence).
  - A fault is `"crash"`, `"recover"`, `"delay"` or
    `{"prepare": {"service": true, "actions": [four actions]}}`.

```console
$ dovetail-auctions run sealed --bids 3,2,0,0 --faults crash,delay
Sealed-bid second-price auction (4 bidders, bids 0–3, crash-recovering server) · offline
Admitted bids (rebuilt from the durable log after a crash and recovery): 3, 2, 0, 0
Winner: bidder 0 · price 2 (second-highest bid)
Balances: bidders 1, 3, 3, 3 · seller 2 (total 12)
Server: 11 command slots executed · clock 3
...
```

The full form, with the file `docs/examples/sealed-rounds.json`:
- In round 1, bidder 0 submits 2. The other bidders send a malformed message, an
  abort and nothing, so none of them is admitted yet.
- In round 2, bidder 0 resubmits 3. The resubmission is ignored, because bidder 0
  is already admitted. Bidders 1 and 2 submit 1 and 3, and bidder 3 abstains.
- Round 3 closes the auction; its submissions are not admitted.
- The aborted prepare in round 1 and the crashes in rounds 1 and 2 do not change
  the result.

```console
$ dovetail-auctions run sealed --input docs/examples/sealed-rounds.json
Sealed-bid second-price auction (4 bidders, bids 0–3, crash-recovering server) · offline
Admitted bids (rebuilt from the durable log after a crash and recovery): 2, 1, 3, abstained
Winner: bidder 2 · price 2 (second-highest bid)
Balances: bidders 3, 3, 1, 3 · seller 2 (total 12)
Server: 14 command slots executed · clock 3
...
```

```console
$ dovetail-auctions guarantees sealed
Sealed-bid second-price auction (4 bidders, bids 0–3, crash-recovering server)
Proved in Lean for this code:
  ✓ Bidding your true value is a dominant strategy: no other report, including abstaining, gives you more.
      Dovetail.Examples.Auction.truthful_report_dominant
  ✓ A truthful bidder never ends with negative utility.
      Dovetail.Examples.Auction.truthful_report_ir
  ✓ The price is at most 3; with no admitted bids nothing is sold.
      Dovetail.Examples.Auction.price_bounded, Dovetail.Examples.Auction.no_participants_no_sale
  ✓ Winner and price agree with the general second-price auction specification.
      Dovetail.Examples.Auction.winner_agreement, Dovetail.Examples.Auction.price_agreement
  ✓ Crashes, aborted preparations and delays do not change the result: the recovered state equals three fault-free rounds over the same actions.
      DovetailAuctions.Core.sealedRun_auction, Dovetail.Examples.Auction.Server.session_projects, Dovetail.Examples.Auction.Server.interruptions_preserve, Dovetail.Examples.Auction.Server.crash_preserves, Dovetail.Examples.Auction.Server.recover_preserves, Dovetail.Examples.Auction.Server.committed_survives_crash
  ✓ The ledger rebuilt from the durable log is consistent, and money is conserved: all balances total 12.
      DovetailAuctions.Core.sealedRun_conservation, Dovetail.Examples.Auction.Server.replay_consistent, Dovetail.Examples.Auction.Server.ledger_conservation
  ✓ Once a bid is admitted, no later message, retry or resubmission can change it; after settlement the state is final.
      Dovetail.Examples.Auction.admission_replay, Dovetail.Examples.Auction.settlement_final
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### vickrey: Vickrey auction

**Rules.** Four bidders. The highest bid wins (ties: lowest bidder number) and pays
the critical price: the lowest bid with which it would still have won.

**Inputs.** `--bids B0,B1,B2,B3`, bids 0–3. Abstaining is not possible here.

```console
$ dovetail-auctions run vickrey --bids 3,2,1,0
Vickrey auction (4 bidders, bids 0–3) · offline
Bids: 3, 2, 1, 0
Winner: bidder 0 · price 2 (critical price)
...
```

Truthful bidding is dominant for each bidder alone, but not for groups. In the
library's example `coalition_gain`, bidder 1 lowers its bid to 0, the winner's price
falls from 2 to 1, and bidder 1 loses nothing:

```console
$ dovetail-auctions run vickrey --bids 3,0,1,0
Vickrey auction (4 bidders, bids 0–3) · offline
Bids: 3, 0, 1, 0
Winner: bidder 0 · price 1 (critical price)
...
```

```console
$ dovetail-auctions guarantees vickrey
Vickrey auction (4 bidders, bids 0–3)
Proved in Lean for this code:
  ✓ The fast implementation computes exactly the specified winner and critical price.
      DovetailAuctions.Core.vickrey_spec, Dovetail.Examples.Vickrey.winner_eq_fold, Dovetail.Examples.Vickrey.price_eq_fold
  ✓ Exactly one bidder receives the item, and it is the winner.
      Dovetail.Examples.Vickrey.allocated_iff_winner, Dovetail.Examples.Vickrey.allocated_unique
  ✓ The winner's utility is its value minus the price; everyone else gets 0.
      Dovetail.Examples.Vickrey.utility_outcome
  ✓ Truthful bidding is a dominant strategy, and everyone bidding truthfully is a Nash equilibrium.
      Dovetail.Examples.Vickrey.dominant_truthful, Dovetail.Examples.Vickrey.truthful_nash
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### procurement: reverse auction

**Rules.** Three suppliers report their costs. The lowest cost wins (ties: lowest
supplier number) and is paid the lowest competing cost. If there is no competitor,
it is paid the buyer's maximum price of 4. The buyer starts with 4.

**Inputs.** `--costs C0,C1,C2`, costs 0–4, or `-` to abstain.

```console
$ dovetail-auctions run procurement --costs 2,1,-
Procurement reverse auction (3 suppliers, costs 0–4, buyer's maximum price 4) · offline
Reported costs: 2, 1, abstained
Winner: supplier 1 · paid 2 (critical threshold)
Balances: buyer 2 · suppliers 0, 2, 0 (total 4)
...
```

```console
$ dovetail-auctions guarantees procurement
Procurement reverse auction (3 suppliers, costs 0–4, buyer's maximum price 4)
Proved in Lean for this code:
  ✓ Reporting your true cost is a dominant strategy, including against abstaining.
      Dovetail.Examples.UseCases.Procurement.report_dominance, Dovetail.Examples.UseCases.Procurement.dominant
  ✓ A truthful supplier never loses money.
      Dovetail.Examples.UseCases.Procurement.participation, Dovetail.Examples.UseCases.Procurement.truthful_nonnegative
  ✓ The winner has the lowest reported cost.
      Dovetail.Examples.UseCases.Procurement.efficient
  ✓ The winner is paid its critical threshold: the lowest competing cost, or the buyer's maximum of 4.
      Dovetail.Examples.UseCases.Procurement.payment_threshold
  ✓ Money is conserved: the buyer and the suppliers always hold 4 in total.
      Dovetail.Examples.UseCases.Procurement.accounting_identity
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### sponsored: sponsored search

**Rules.** Three advertisers report a value per click. The top slot gives 2 clicks and
the second slot 1 click. Higher values get better slots (ties: lowest number).
Payments are VCG: each advertiser pays the value its presence costs the others. Each
advertiser starts with a budget of 8.

**Inputs.**
- `--values V0,V1,V2`: values per click 0–4, or `-` to abstain (counts as 0).
- `--compare-gsp`: also show what the generalized second-price (GSP) rule would
  charge for the same bids. This is for comparison only.

```console
$ dovetail-auctions run sponsored --values 4,3,1 --compare-gsp
Sponsored search (3 advertisers, 2 slots, VCG payments) · offline
Values per click: 4, 3, 1
  advertiser 0: top slot (2 clicks) · pays 4 · wallet 4
  advertiser 1: second slot (1 click) · pays 1 · wallet 7
  advertiser 2: no slot · pays 0 · wallet 8
Platform revenue 5 (total 24)
For comparison, generalized second price would charge: 6, 1, 0 (not truthful; see the stated limit)
...
```

The proved limit `GSP_not_truthful` uses exactly these values (4, 3, 1).

With truthful bids, GSP charges advertiser 0 a price of 6 for 2 clicks, a utility of
4 × 2 − 6 = 2. If advertiser 0 shades its bid to 2, it drops to the second slot and
pays 1 for 1 click, a utility of 4 − 1 = 3. VCG, which the program uses, has no such
gain: truthful, advertiser 0 pays 4 for 2 clicks (utility 4); shaded, it pays 1 for
1 click (utility 3).

```console
$ dovetail-auctions run sponsored --values 2,3,1 --compare-gsp
Sponsored search (3 advertisers, 2 slots, VCG payments) · offline
Values per click: 2, 3, 1
  advertiser 0: second slot (1 click) · pays 1 · wallet 7
  advertiser 1: top slot (2 clicks) · pays 3 · wallet 5
  advertiser 2: no slot · pays 0 · wallet 8
Platform revenue 4 (total 24)
For comparison, generalized second price would charge: 1, 4, 0 (not truthful; see the stated limit)
...
```

```console
$ dovetail-auctions guarantees sponsored
Sponsored search (3 advertisers, 2 slots, VCG payments)
Proved in Lean for this code:
  ✓ Bidding your true value per click is a dominant strategy, including against abstaining.
      Dovetail.Examples.UseCases.SponsoredSearch.local_dominance, Dovetail.Examples.UseCases.SponsoredSearch.dominant
  ✓ A truthful advertiser never ends with negative utility.
      Dovetail.Examples.UseCases.SponsoredSearch.participation
  ✓ Each slot goes to at most one advertiser, and the assignment maximises the total value of the clicks.
      Dovetail.Examples.UseCases.SponsoredSearch.feasible, Dovetail.Examples.UseCases.SponsoredSearch.efficient
  ✓ Every charge is below 9, and money is conserved: wallets and platform always hold 24 in total.
      Dovetail.Examples.UseCases.SponsoredSearch.charge_bounded, Dovetail.Examples.UseCases.SponsoredSearch.accounting_identity
Proved limits:
  ! The generalized second-price rule (shown only for comparison) is not truthful: there are bids where shading pays.
      Dovetail.Examples.UseCases.SponsoredSearch.GSP_not_truthful
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### combinatorial: combinatorial VCG auction

**Rules.**
- Any number of bidders report a value for bundles of items. The program considers
  every allowed assignment of items to bidders and picks the one with the highest
  total reported value (ties: the first found).
- Payments are Clarke-pivot (VCG).
- Values are whole numbers from 0 to a bound B; each bidder's deposit is B.
- The empty assignment is always allowed, because the proved guarantee assumes it.

**Inputs.**
- `--preset scenario`: the library's example. Bidder 0 wants both a CPU and a GPU,
  worth 10; bidders 1 and 2 each want one of them, worth 6 each.
- `--input FILE`: an object with these keys.
  - `bidders`, `items` and `bound`.
  - `bids`: one entry per bidder, each one of:
    - `null`: abstain;
    - `{"wants": [items], "value": v}`: v for any bundle containing those items;
    - `{"bundles": [{"items": [...], "value": v}, ...]}`: exact bundles. Unlisted
      bundles are worth 0.
  - `allowed` (optional): a list of assignments. Each assignment lists, for every
    item, the bidder who gets it or `null`.

Size limit: (bidders + 1)^items must be at most 50,000. This bounds the run time
(about 13 s at the limit); it is not a limit of the proofs.

The library's scenario (`optimal_split`, `welfare_twelve`):

```console
$ dovetail-auctions run combinatorial --preset scenario
Combinatorial VCG auction (any number of bidders and items) · offline
3 bidders · 2 items · values 0 to 20 · all assignments allowed
  item 0: bidder 1
  item 1: bidder 2
  bidder 0: receives nothing · pays 0
  bidder 1: receives item 0 · pays 4
  bidder 2: receives item 1 · pays 4
Reported welfare: 12
...
```

Exact bundles (`docs/examples/combinatorial.json`):

```console
$ dovetail-auctions run combinatorial --input docs/examples/combinatorial.json
Combinatorial VCG auction (any number of bidders and items) · offline
3 bidders · 3 items · values 0 to 10 · all assignments allowed
  item 0: bidder 0
  item 1: bidder 0
  item 2: bidder 2
  bidder 0: receives items 0, 1 · pays 8
  bidder 1: receives nothing · pays 0
  bidder 2: receives item 2 · pays 0
Reported welfare: 12
...
```

Restricting the allowed assignments keeps truthfulness but can lose welfare. In
`docs/examples/combinatorial-restricted.json`, only "bidder 0 gets both items" (and
the empty assignment) is allowed. The welfare is 10 instead of 12, as in
`restricted_range_loss`:

```console
$ dovetail-auctions run combinatorial --input docs/examples/combinatorial-restricted.json
Combinatorial VCG auction (any number of bidders and items) · offline
3 bidders · 2 items · values 0 to 20 · allowed assignments: given list (plus the empty one)
  item 0: bidder 0
  item 1: bidder 0
  bidder 0: receives items 0, 1 · pays 0
  bidder 1: receives nothing · pays 0
  bidder 2: receives nothing · pays 0
Reported welfare: 10
...
```

```console
$ dovetail-auctions guarantees combinatorial
Combinatorial VCG auction (any number of bidders and items)
Proved in Lean for this code:
  ✓ Reporting your true value for every bundle is a dominant strategy.
      Dovetail.Mechanisms.Combinatorial.dominant, Dovetail.Mechanisms.Combinatorial.dominant_truthful, Dovetail.Mechanisms.Combinatorial.bundle_truthfulness
  ✓ A truthful bidder never ends with negative utility.
      Dovetail.Mechanisms.Combinatorial.participation, Dovetail.Mechanisms.Combinatorial.individual_rationality
  ✓ The chosen assignment is one of the allowed assignments (the empty assignment is always allowed).
      Dovetail.Mechanisms.Combinatorial.feasible, Dovetail.Mechanisms.Combinatorial.allocation_feasible, DovetailAuctions.Core.allowed_empty
  ✓ It maximises the total reported value among the allowed assignments.
      Dovetail.Mechanisms.Combinatorial.efficient, Dovetail.Mechanisms.Combinatorial.allocation_efficient
  ✓ No bidder is paid, and no bidder pays more than its reported value for what it receives.
      Dovetail.Mechanisms.Combinatorial.no_subsidy, Dovetail.Mechanisms.Combinatorial.charge_le_value
  ✓ Escrow: payments never exceed a bidder's deposit (the value bound), and deposits are fully accounted for.
      Dovetail.Mechanisms.Combinatorial.escrow_accounting_identity, Dovetail.Mechanisms.Combinatorial.solvent
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### cost-sharing: Moulin cost sharing over shared resources

**Rules.**
- Each participant needs some resources. Each resource has a cost, split equally
  among the served participants who need it.
- Participants bid what service is worth to them.
- The program repeatedly removes the participants whose share exceeds their bid. The
  rest are served and pay their shares.
- Abstaining participants are never served.

**Inputs.**
- `--preset infrastructure`: 4 participants and 2 resources of cost 6.
- `--preset subscription`: 3 participants and 1 resource of cost 6.
- `--bids B0,B1,...`: bids 0 to the bound, or `-` to abstain. Optional with a preset.
- Custom instance:
  - `--participants N --resources M --bound B`;
  - `--costs C0,...` with whole-number costs;
  - `--needs "R+R;R;..."`: the resources each participant needs, `+` within a
    participant and `;` between participants;
  - or the same keys in `--input FILE`, with `needs` as a list of lists.

The library's scenario (`infrastructure_settlement`):

```console
$ dovetail-auctions run cost-sharing --preset infrastructure
Moulin cost sharing over shared resources (any number of participants and resources) · offline
4 participants · 2 resources · bids 0 to 10
Bids: 7, 6, 5, 1
Served: 0, 1, 2
Payments: 3, 6, 3, 0 · cost of the used resources 12
...
```

The same instance written out by hand (`docs/examples/cost-sharing.json`):

```console
$ dovetail-auctions run cost-sharing --input docs/examples/cost-sharing.json
Moulin cost sharing over shared resources (any number of participants and resources) · offline
4 participants · 2 resources · bids 0 to 10
Bids: 7, 6, 5, 1
Served: 0, 1, 2
Payments: 3, 6, 3, 0 · cost of the used resources 12
...
```

Coalition resistance does not mean availability. In `withdrawal_sabotage`,
participant 1 withdraws. It had zero utility anyway, and now only participant 0 is
served:

```console
$ dovetail-auctions run cost-sharing --preset infrastructure --bids 7,-,5,1
Moulin cost sharing over shared resources (any number of participants and resources) · offline
4 participants · 2 resources · bids 0 to 10
Bids: 7, abstained, 5, 1
Served: 0
Payments: 6, 0, 0, 0 · cost of the used resources 6
...
```

```console
$ dovetail-auctions guarantees cost-sharing
Moulin cost sharing over shared resources (any number of participants and resources)
Proved in Lean for this code:
  ✓ Reporting your true value is a dominant strategy, and no group can misreport so that a member gains while no member loses.
      Dovetail.Mechanisms.CostSharing.Rule.dominant, Dovetail.Mechanisms.CostSharing.Rule.strategyproof, Dovetail.Mechanisms.CostSharing.Rule.group_strategyproof
  ✓ A truthful participant never ends with negative utility.
      Dovetail.Mechanisms.CostSharing.Rule.participation, Dovetail.Mechanisms.CostSharing.Rule.individually_rational
  ✓ Every served participant can afford its share, and the served group is the largest such group.
      Dovetail.Mechanisms.CostSharing.Rule.choose_affordable, Dovetail.Mechanisms.CostSharing.Rule.greatest
  ✓ Participants who abstain are never served, and every payment is between 0 and the bid bound.
      Dovetail.Mechanisms.CostSharing.Rule.abstention_excluded, Dovetail.Mechanisms.CostSharing.Rule.payment_bounded
  ✓ Payments cover exactly the cost of the resources the served group uses.
      DovetailAuctions.Core.costSharing_balance, Dovetail.Mechanisms.CostSharing.Resources.payment_balance, Dovetail.Mechanisms.CostSharing.Resources.budget_balance
  ✓ Escrow: deposits (the bid bound) and payments are fully accounted for.
      Dovetail.Mechanisms.CostSharing.Rule.escrow_accounting_identity
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### bandwidth: proportional-share bandwidth market

**Rules.** Two clients bid 0–2 and receive bandwidth in proportion to their bids,
paying their bids. A full unit is worth 3 to each client; each starts with 2. The
recommended bid is 1, which is the only pure equilibrium.

**Inputs.** `--bids B0,B1`, bids 0–2, or `-` to abstain (counts as 0).

```console
$ dovetail-auctions run bandwidth --bids 1,1
Bandwidth market (2 clients, one unit, proportional shares) · offline
Bids: 1, 1 (an abstention counts as 0)
  client 0: pays 1 · share 1/2 · utility 1/2 · wallet 1
  client 1: pays 1 · share 1/2 · utility 1/2 · wallet 1
Revenue 2 (total 4)
...
```

Escalating both bids to 2 gives the same shares and lower utility
(`bid_escalation_hurts`):

```console
$ dovetail-auctions run bandwidth --bids 2,2
Bandwidth market (2 clients, one unit, proportional shares) · offline
Bids: 2, 2 (an abstention counts as 0)
  client 0: pays 2 · share 1/2 · utility -1/2 · wallet 0
  client 1: pays 2 · share 1/2 · utility -1/2 · wallet 0
Revenue 4 (total 4)
...
```

```console
$ dovetail-auctions guarantees bandwidth
Bandwidth market (2 clients, one unit, proportional shares)
Proved in Lean for this code:
  ✓ Bidding the recommended 1 is a Nash equilibrium, and it is the only pure equilibrium.
      Dovetail.Examples.UseCases.BandwidthMarket.recommended_nash, Dovetail.Examples.UseCases.BandwidthMarket.unique_pure_equilibrium
  ✓ Shares are never negative and never exceed the capacity; with any positive bid the whole unit is allocated.
      Dovetail.Examples.UseCases.BandwidthMarket.capacity, Dovetail.Examples.UseCases.BandwidthMarket.no_negative_share
  ✓ Money is conserved: wallets and revenue always hold 4 in total.
      Dovetail.Examples.UseCases.BandwidthMarket.accounting_identity
  ✓ In the equilibrium each client gets utility 1/2.
      Dovetail.Examples.UseCases.BandwidthMarket.equilibrium_participation
Proved limits:
  ! Escalating both bids to 2 gives the same shares and lower utility for both.
      Dovetail.Examples.UseCases.BandwidthMarket.bid_escalation_hurts
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### public-project: funding a public project

**Rules.**
- Three residents report what a project costing 4 is worth to them.
- It is built when the reported values total at least 4.
- Each resident pays the Clarke-pivot charge: the part of the cost the others' values
  do not cover. A sponsor covers the rest.

**Inputs.** `--values V0,V1,V2`, values 0–4, or `-` to abstain (counts as 0).

```console
$ dovetail-auctions run public-project --values 3,2,1
Public project (3 residents, cost 4, Clarke-pivot funding) · offline
Reported values: 3, 2, 1
Decision: build (cost 4)
Charges (Clarke pivot): 1, 0, 0 · sponsor subsidy 3
Balances: residents 3, 4, 4 · sponsor 1 · operator 4 (total 16)
...
```

```console
$ dovetail-auctions guarantees public-project
Public project (3 residents, cost 4, Clarke-pivot funding)
Proved in Lean for this code:
  ✓ Reporting your true value is a dominant strategy, including against abstaining.
      Dovetail.Examples.UseCases.PublicProject.report_dominance, Dovetail.Examples.UseCases.PublicProject.dominant
  ✓ A truthful resident never ends with negative utility.
      Dovetail.Examples.UseCases.PublicProject.participation
  ✓ The project is built exactly when building maximises total welfare (values minus the cost of 4).
      Dovetail.Examples.UseCases.PublicProject.efficient
  ✓ Each charge is below 5, residents never pay more than the cost of 4 in total, and money is conserved (16 in total).
      Dovetail.Examples.UseCases.PublicProject.charge_bounded, Dovetail.Examples.UseCases.PublicProject.no_excess_tax, Dovetail.Examples.UseCases.PublicProject.funded_accounting_identity
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### bilateral: bilateral trade at a fixed price

**Rules.** A buyer and a seller report values 0–4. They trade at price 2 exactly when
the buyer reports at least 2 and the seller at most 2. The buyer starts with 4 and the
seller with the item.

**Inputs.** `--buyer V --seller V`, values 0–4, or `-` to abstain.

```console
$ dovetail-auctions run bilateral --buyer 3 --seller 1
Bilateral trade at a fixed price of 2 · offline
Buyer value 3 · seller value 1 · price 2
Trade at price 2
Buyer: money 2, items 1 · seller: money 2, items 0
...
```

A fixed price misses some beneficial trades (`inefficient`). With buyer value 1 and
seller value 0, trading would help both, but there is no trade:

```console
$ dovetail-auctions run bilateral --buyer 1 --seller 0
Bilateral trade at a fixed price of 2 · offline
Buyer value 1 · seller value 0 · price 2
No trade
Buyer: money 4, items 0 · seller: money 0, items 1
...
```

```console
$ dovetail-auctions guarantees bilateral
Bilateral trade at a fixed price of 2
Proved in Lean for this code:
  ✓ Reporting your true value is a dominant strategy for both buyer and seller.
      Dovetail.Examples.UseCases.BilateralTrade.local_dominance, Dovetail.Examples.UseCases.BilateralTrade.dominant
  ✓ A truthful trader never ends with negative utility.
      Dovetail.Examples.UseCases.BilateralTrade.participation
  ✓ Trade happens only if both submit, the buyer bids at least 2 and the seller asks at most 2.
      Dovetail.Examples.UseCases.BilateralTrade.voluntary
  ✓ Money (4) and the item (1) are conserved.
      Dovetail.Examples.UseCases.BilateralTrade.accounting_identity
Proved limits:
  ! Some mutually beneficial trades are missed, and a midpoint-price rule would be manipulable.
      Dovetail.Examples.UseCases.BilateralTrade.inefficient, Dovetail.Examples.UseCases.BilateralTrade.midpoint_manipulable
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

### posted-price: posted-price exchange

**Rules.** The price is posted at 2. The buyer (value 0–4) and the seller (cost 0–4)
each accept or reject; they trade if both accept. The program shows the recommended
choices: accept exactly when the trade is profitable for you.

**Inputs.** `--value V --cost C`, both 0–4.

```console
$ dovetail-auctions run posted-price --value 3 --cost 1
Posted-price exchange at a price of 2 · offline
Buyer value 3 · seller cost 1 · posted price 2
Recommended: buyer accepts · seller accepts
Trade at price 2
Utilities: buyer 1 · seller 1
...
```

The proved limit `gains_from_trade_missed`: with buyer value 1 and seller cost 0,
both following the recommendation means no trade, although trading would help both:

```console
$ dovetail-auctions run posted-price --value 1 --cost 0
Posted-price exchange at a price of 2 · offline
Buyer value 1 · seller cost 0 · posted price 2
Recommended: buyer rejects · seller accepts
No trade
Utilities: buyer 0 · seller 0
...
```

```console
$ dovetail-auctions guarantees posted-price
Posted-price exchange at a price of 2
Proved in Lean for this code:
  ✓ Accepting exactly when the trade is profitable for you is a dominant strategy.
      Dovetail.Examples.PostedPrice.dominant
  ✓ Following the recommendation never gives negative utility, and both following it is a Nash equilibrium.
      Dovetail.Examples.PostedPrice.individual_rational, Dovetail.Examples.PostedPrice.truthful_nash
Proved limits:
  ! At the fixed price of 2 some gains from trade are missed (buyer value 1, seller cost 0).
      Dovetail.Examples.PostedPrice.gains_from_trade_missed
Proved for the Lean functions this program calls. Not proved: this interface, the Lean-to-C compiler, the C compiler, the Lean runtime and the operating system.
```

## Web interface (unverified)

`webapp/` holds a local web interface that shows the same mechanisms in a browser:

```sh
python3 webapp/server.py      # from lean2exec/; opens http://127.0.0.1:8765/
```

**It is unverified plumbing.** The page and its Python server only pass your inputs
to this executable and display what it returns. Every result is computed by the
executable, and the executable's own text output is shown next to each result so
that you can compare. The page and the server are not proved and are not covered
by any guarantee. Everything shown, including that output panel and the hash in
the header, passes through them, so a modified server could show anything: to
check a result independently, run the command line shown with it in a terminal.
See `webapp/README.md`.

## Checking which program you have

`dovetail-auctions provenance` prints:
- the program version and release name;
- the Lean version and toolchain commit;
- the target, and the path and SHA-256 of the running file.

This self-check is a convenience, not a security check. A modified program can print
anything. To verify a download, run `sha256sum` yourself and compare with a hash you
trust: the one in the release's signed files (once releases are published; see
`docs/VERIFICATION.md`), or the one from your own build of the same commit, since the
build is reproducible.

## Limits

- **Sizes.** The fixed-size mechanisms (all except `combinatorial` and
  `cost-sharing`) have the sizes and constants of their Lean definitions; only the
  bids and choices vary. `combinatorial` and `cost-sharing` are proved for every
  size, and the program caps their size only to bound run time.
- **Online mode** is not available yet; it runs offline.
- **What the guarantees cover.** They are theorems about the Lean functions the
  program calls. They do not cover this interface, the compilers, the runtime or the
  operating system. The build checks that the program reaches the proved code only
  through its verified core and uses no code implemented outside Lean's core
  libraries.
- **Not included.** These Dovetail mechanisms are not in the program:
  - the general n-bidder second-price auction, which is not computable as written;
  - fragment funding and multi-unit auctions, which use real numbers;
  - Groves, which is symbolic;
  - the Rust auction, which verifies Rust code;
  - mechanisms that are not markets.
