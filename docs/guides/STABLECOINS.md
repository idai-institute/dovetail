# Stablecoins: Terra, rational runs, and the cost of a guarantee

Dovetail formalizes a mechanism by which a Terra-like system can suffer a
rational run, an automatically managed cash-reserve alternative, and an
uncollateralized alternative whose redemption guarantee is conditional on
outside demand. It also proves a sharp minimum-collateral formula and an
algorithm that settles all claims when that bound is met.

**There is no unconditional proof that a real-world dollar stablecoin never
crashes.** The reserve design proves solvency and par redemption within a
specified cash-and-settlement substrate. The endogenous design cannot promise
par after all outside demand disappears. Both limitations have checked failure
witnesses. These are mathematical designs, not deployed contracts.

The [certificate](../../Dovetail/Examples/Stablecoin.lean) has 17 requirements,
selected by [protocols/stablecoin.json](../../protocols/stablecoin.json). Import
`Dovetail.Examples.Stablecoin` or the individual modules below. All six new
production modules are imported by `Dovetail.lean` and covered by `Audit.lean`.

## Historical grounding and abstraction

The original [Terra protocol documentation](https://classic-docs.terra.money/docs/learn/protocol.html)
describes burning UST to mint oracle-valued LUNA, and the reverse operation for
expansion. It identifies arbitrageurs as the agents expected to restore the peg.
Those conversions deliver tokens, not an external dollar reserve.

The [market-module specification](https://classic-docs.terra.money/docs/develop/module-specifications/spec-market.html)
documents virtual constant-product pools, an imbalance variable, pool recovery,
and a swap spread. Its virtual pools are distinct from a secondary exchange's
actual cash inventory. The formal model keeps this distinction: `virtualQuote`
models an initially balanced virtual quote; `Pool` models external LUNA/cash
liquidity. General redemption accepts a spread parameter.

The Richmond Fed's July 2022 [analysis of Terra's failure](https://www.richmondfed.org/publications/research/economic_brief/2022/eb_22-24)
describes liquidity withdrawal, exits from Anchor, LUNA issuance during UST
redemptions, insufficient rescue resources, and eventual blockchain halts. It
also discusses spreads, oracle delay, and the yield subsidy. These observations
motivate the modeled feedback and funding constraints.

The mathematical inference is narrower than a reconstruction of May 2022:
**the mint/burn mechanism admits a rational run and severe liquidation losses
under finite executable liquidity.** No attack, stale oracle, validator fault,
or prior zero LUNA price is needed in the witness. It does not prove that its
parameters describe the actual market, that collapse was inevitable, or that a
particular participant caused the historical event. Historical claims are
sourced context, not Lean theorems about blockchain data.

## Parties and their interaction

| Party | Formal representation and boundary |
| --- | --- |
| UST holders / Anchor depositors | Two strategic holders choose early exit or one-period delay. Their cash-linear payoff comes from executed redemptions plus a stated continuation benefit. |
| Arbitrageurs | Burn UST, receive LUNA, sell into the external pool. `arbitrageProfit` subtracts UST purchase cost and execution cost. Discounted UST need not yield positive profit. |
| LUNA holders | Expansion burns privately held LUNA; contraction dilutes outstanding LUNA. `expansion_reaches_start` reaches the stress state without depositing new cash. |
| External buyers / market makers | A constant-product pool pays cash for newly minted LUNA. Its pricing rule is assumed; a strategic equilibrium of liquidity providers is not proved. |
| Oracle reporters / validators | The run witness refreshes the oracle to the pool spot price after each sale and assumes enabled execution. Consensus, voting incentives, halts and governance are outside this model. |
| Anchor | Principal custody and a finite yield-budget abstraction are separate from UST issuance. Its influence on holder decisions is a continuation-utility parameter; a full lending/aUST model is not supplied. |
| Rescue sponsor / LFG-like actor | `rescue_insufficient` includes finite rescue cash in the funding bound. No assumed sponsor commitment creates an unlimited bailout. |
| Issuer / governance in the reserve alternative | May mint against funded deposits and withdraw only surplus. All admitted requests preserve the backing invariant. Economic ownership of surplus is outside the specification. |

## The Terra mechanism and rational-run theorem

[Terra.lean](../../Dovetail/Finance/Stablecoin/Terra.lean) uses real quantities. Let
`q` be burned UST, `p > 0` the LUNA oracle price, `f` the spread, and `x, c > 0`
the external pool's LUNA and cash inventories:

```
new LUNA m = q (1 − f) / p
cash received = c m / (x + m)
new pool = (x + m, c x / (x + m))
```

The pool conserves its product and cash paid plus cash remaining. Every positive
sale lowers its LUNA spot price. Lower oracle prices mint more LUNA for the same
UST face amount. There is no finite upper bound on issuance as the oracle price
approaches zero through positive prices.

With a fresh oracle `p = c/x` and no spread, the cash received simplifies to
`c q / (c + q)`, strictly less than `q` for any positive redemption. A nonnegative
spread cannot improve that result. This is finite-trade price impact, not a
claim that every small trade produces a large depeg. For **any finite sequence**
of nonnegative LUNA sales without cash replenishment, cumulative proceeds are
strictly less than the initial pool cash. Printing tokens does not change that
funding constraint.

[Run.lean](../../Dovetail/Finance/Stablecoin/Run.lean) checks this illustrative path:

| Quantity | Before exits | After first 1 UST exit | After second 1 UST exit |
| --- | ---: | ---: | ---: |
| Outstanding UST | 2 | 1 | 0 |
| Total LUNA / pool LUNA | 1 | 2 | 6 |
| Pool cash | 1 | 1/2 | 1/6 |
| LUNA spot | 1 | 1/4 | 1/36 |
| Cash received on this exit | — | 1/2 | 1/3 |

The fresh oracle causes the second exit to mint four LUNA. Together, the two
holders realize only `5/6` cash for two face-value claims. `Crash` means LUNA's
spot falls by more than 90% and aggregate realized UST exit proceeds are less
than half face value. It does **not** define a UST exchange spot-price path.
There are no UST claims left after this illustrative full liquidation.

For the game, tied exit times get fair ordering, so each holder's expected cash
is `5/12`. If one exits earlier, the early holder gets `1/2` and the late holder
gets `1/3`. Waiting earns net continuation utility `b`, representing the value
the holder assigns to one more period, including expected yield and its risks.
It is not extra pool cash and is not fixed to Anchor's historical annual rate.

If `b < 1/12`, early exit is strictly better against either action by the other
holder. The all-exit profile is therefore the **unique pure-strategy Nash
equilibrium**. A witness uses positive `b = 1/24`. Its swaps execute through
Dovetail's actual `Program`/`Service` semantics. If `b ≥ 1/12`, all-wait is an
equilibrium instead. This sensitivity is proved too; a model assumption is not
being passed off as an inevitable historical prediction.

## External-collateral design

[Reserve.lean](../../Dovetail/Finance/Stablecoin/Reserve.lean) specifies an automatic
cash-reserve coin in integer units of a chosen external numeraire:

1. Mint `q` coins only by atomically moving `q` of the caller's existing cash
   into the reserve.
2. Redeem `q` owned coins by burning them and atomically transferring `q` cash
   from the reserve to the holder.
3. Allow coin transfers, cash donations, durable restart, and withdrawals of
   reserve surplus above total outstanding coins.

For arbitrary adaptive randomized clients, every supported state satisfies:

```
sum of coin balances ≤ reserve
reserve + sum of external cash balances = initial cash
```

Every owned redemption is accepted and credits its entire face amount. A full
run clears all balances in any covering order, including duplicate account
visits. The guarantee is not obtained by pausing redemptions, cancelling claims,
rebasing balances, or requiring other holders to wait. The generic theorem
applies to arbitrary finite executions; the arena theorem covers every finite
strategy prefix. It supplies no scheduler-fairness bound for an unsubmitted or
censored request.

This is algorithmically administered **external backing**, not a purely
endogenous stabilizer. The cash substrate assumes stable value, authentic
account operations, durable custody and atomic available settlement. A real
reserve asset or custodian can fail those premises. A regression removes the
reserve and proves actual redemption refusal. Smart-contract implementation,
cryptography, settlement finality and physical cash are separate obligations.

## How low can collateralization go?

[Collateral.lean](../../Dovetail/Finance/Stablecoin/Collateral.lean) gives a necessary
and sufficient bound for aggregate full-par liquidation. Let:

- `S` = outstanding dollar liabilities;
- `C` = pre-stress external collateral value;
- `r > 0` = guaranteed net dollars realized per dollar of collateral;
- `B` = guaranteed additional executable buying support during redemption.

Then:

```
robust full-redemption funding ⇔ r C + B ≥ S
minimum C = max(0, (S − B) / r)
```

`r` includes price losses, fees, slippage and settlement costs. `B` is fresh
cash available to buy newly issued equity; it must not count cash already in
`C`. Market capitalization is not such a guarantee. The bound assumes all
resources arrive within the promised redemption horizon.

| Net retained value `r` | Guaranteed support `B/S` | Minimum external collateral `C/S` |
| ---: | ---: | ---: |
| 100% | 0% | **100%** |
| 80% | 0% | **125%** |
| 60% | 0% | **166⅔%** |
| 100% | 30% | **70%** |
| 80% | 30% | **87.5%** |
| 100% | 100% | **0%**, entirely dependent on buyers |

These ratios are checked exact arithmetic. The minimum is attained and every
smaller nonnegative collateral amount has an admitted stress scenario in which
any budget-feasible payout falls short. `frontier_funds_liquidation` constructs
the positive side: realize collateral, spend reserves first, then sell equity
against the remaining buyer budget. Every valid partial settlement preserves
coverage, and the entire remaining supply can be paid at once. This liquidation
algorithm is distinct from the continuously operating integer reserve ledger.

Without guaranteed outside buying support, **100% lossless cash is optimal** in
this budget model. For collateral whose realizable value can fall all the way
to zero, no finite collateral amount guarantees positive fixed-dollar claims
without another source of payment. These bounds exclude fiscal backing,
enforceable external guarantees or other cash sources unless explicitly counted.

## Without external collateral

[Endogenous.lean](../../Dovetail/Finance/Stablecoin/Endogenous.lean) designs an
aggregate demand-capped equity-auction algorithm. It holds no external reserve.
Issuance is capped by observed executable buying demand. Redemption burns claims
only in an atomic exchange where newly issued equity sells for the full face
amount; the number of equity shares per dollar can change. The module models
liability admission and settlement, not an economy that creates willing buyers
or the ownership/distribution of newly issued stablecoins.

The protocol deducts each payment from the outside buying budget and from
outstanding claims. It permits arbitrary demand updates, including zero. Under
the explicit `AdmissibleTrace` contract, demand shocks never remove cash needed
for remaining claims: losses may consume unused headroom. Induction proves
every owned redemption succeeds, and the whole supply can be redeemed. This
is a conditional no-default theorem; it neither establishes that buyers will
honor that contract nor proves rational equity demand.

A checked execution issues a claim while support is available, then sets demand
to zero, then attempts redemption. The request fails. The demand action is not
rejected by the protocol. Thus a circuit breaker cannot masquerade as successful
redemption. Escrowing the buyer budget would provide backing; leaving it
unescrowed retains buyer and demand risk. Cancelling or rebasing the claim would
change the promise rather than pay it. Positive fixed-dollar obligations with
zero realizable outside value cannot all be discharged by an internal algorithm.

## Solvency, redemption, and market price are different

Neither accounting theorem controls a secondary exchange's price directly.
`peg_band` states the extra market condition: if profitable mint/redeem arbitrage
is executable and absent outside friction `e`, then `1−e ≤ price ≤ 1+e`.
With zero friction, that condition implies price exactly one. Access, capital,
fees, settlement risk and delays can invalidate this premise even for a solvent
issuer. A holder's ability to redeem and a continuously observed exchange peg
must not be conflated.

## Reproduce and extend

See the [scoped validation record](../../review/stablecoin-validation.md) for the
checked input fingerprint, whole-library axiom audit, module replay reports and
the 17-requirement certificate result.

Run one proof command at a time under the shared-host limiter:

```sh
python3 scripts/resource_limited_run.py -- lake build
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 Audit.lean
python3 scripts/resource_limited_run.py -- lake env lean -t0 -j1 tests/StablecoinRegressions.lean
python3 scripts/resource_limited_run.py -- python3 scripts/dovetail.py check protocols/stablecoin.json
```

The [regressions](../../tests/StablecoinRegressions.lean) cover funded issuance,
both full-run orders, transfers and self-transfers, unfunded minting, surplus
theft, duplicate redemption, custody loss, unbacked issuance, endogenous demand
failure through the DSL, sub-minimum collateral, partial backing and incentive
sensitivity. They recursively audit their logical dependencies. The full
validator includes this file and automatically discovers the new manifest.

The manifest is v1: it checks the 17 propositions and their logical dependencies,
and its `check` command replays proof bodies. It does not claim a v3 typed
deployment assumption-package audit. The source-grounding and economic
assumptions above remain review obligations. No historical calibration,
probability of the 2022 crash, strategic liquidity-provider equilibrium,
unconditional demand support, or deployed stablecoin is claimed.
