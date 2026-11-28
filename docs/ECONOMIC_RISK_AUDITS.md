# Economic-risk audits of smart-contract mechanisms

This development formalizes candidate findings from public smart-contract
source and protocol documentation. Its purpose is to distinguish a real economic
possibility from an intuitive story. Each protocol has a separate Dovetail bundle
and kernel-checked certificate under `protocols/economic-risks/`.

The proofs use exact real-valued accounting. They establish implications and
counterexample witnesses inside the stated mechanism models. They do not prove
that public source equals current deployment bytecode, that an economically
eligible transaction will be included, that an external asset has a particular
price, or that a protocol team has not privately documented the risk. Those are
deployment and disclosure-review obligations. Deployed parameters cited below,
such as LLTVs and oracle forms, come from the reviewed public source. Statements
about current accounts, prices or quotes come from separate reviews whose dated
data is not included in this repository, so they are not verified here.

## Results

| Protocol | Proved result | What is not proved | Revised assessment |
| --- | --- | --- | --- |
| E-Pay USD.P | Every eligible all-debt liquidation loses money at a $1 USD.P price when execution cost is nonnegative. Any non-loss-making liquidation requires USD.P below $1. | A matching live deployment or executable collateral sale. | **Mechanism confirmed.** Live exposure remains unverified. |
| StableBase | Below the threshold, every repayment-only debt path remains below it. Repayment bought below peg has positive private surplus and reduces debt. | That new borrowing never arrives or that the system can never cross the threshold. | **Feedback risk confirmed; permanent deadlock is conditional.** |
| JuiceDollar | Cross-redemption replaces healthy backing with impaired backing, leaves JUSD claims unchanged, and reduces reserve value by exactly the arbitrageur's gross profit. | That emergency action cannot preempt the path or every bridge has sufficient accounting capacity. | **Mechanism confirmed under explicit capacity conditions.** |
| Goldfinch | Checkpoint-first pricing transfers `qL/T` of a pending loss away from queued shares and onto residual shares. With zero cash, no positive queued payout occurs in the modeled gate. | That a pending on-chain writedown and allocable cash coincide at a future epoch. | **Allocation defect confirmed; present exploitability is conditional.** |
| Clearpool | A feasible lender withdrawal can move a below-threshold pool exactly to warning. From 85% to 99%, the withdrawal is `14/99` of initial supply and leaves `17/1980` as cash. | Default without five days of failed cure, or borrower insolvency. | **Lender-triggered warning confirmed; forced default is conditional.** |
| Wildcat | At the exact reserve minimum, every positive funded withdrawal causes a shortfall of `(1-r)x`; depositing that amount cures it exactly. Retained balances earn positive penalty only over a positive penalized interval. | Profit when the borrower cures inside the grace period or later defaults on the accrued fee. | **Delinquency trigger confirmed; extraction is conditional and low severity.** |
| Maple × Morpho and Euler | The gap between the deployed gross oracle price and impairment-aware exit price is the pro-rata unrealized loss. An impairment above `1-LLTV` makes a maximum-leverage position insolvent at exit value while healthy to the oracle. | That a future Maple loan has a residual impairment of the modeled size or discounted collateral is available in size. | **Cross-protocol price mismatch confirmed in the source models of both lending systems; current activation is conditional.** |
| USD3 × Pendle × Morpho | Junior protection absorbs the first loss, but a residual senior loss reduces PT redemption value. The PT oracle is modeled as time-only, so it does not respond to recovery (a modelling assumption, not a proved result); each stale extra draw increases shortfall one-for-one, and a solvent non-recourse owner drawing to the stale limit captures exactly the displayed-value gap. | That the concentrated private-credit borrower defaults, the recovery amount, or that an owner draws before intervention. | **Persistent PT semantic mismatch and rational max-draw incentive confirmed; activation is conditional.** |
| sUSDv × Vesper × 3Jane × Morpho | The modeled downstream oracle does not read unreported reserve recovery (a modelling assumption, not a proved result). At the reported limit, lower fee-adjusted recovery creates hidden shortfall, and each stale extra draw adds shortfall one-for-one. | That the 3Jane allocation loses value, the loss-report delay, intervention, msUSD recovery, or permanent reserve loss. | **USD3 propagation path confirmed; downstream activation is conditional.** |
| ynRWAx × Euler | ERC-4626 accounting value can hide recovery insolvency, and a 5% oracle discount cannot make liquidation profitable when realizable value is more than 5% below that accounting price. | Final redemption recovery, future secondary-market prices, legal enforcement, and exact liquidation proceeds after price impact. | **Hidden-insolvency and unprofitable-liquidation mechanism confirmed in the model; current exposure is not verified here.** Final lender loss remains recovery-dependent. |
| fxSAVE × Pendle × Morpho | fxSP NAV falls pro rata with its fxUSD exposure. The PT feed is modeled as time-only and the direct fxSAVE feed as following NAV (modelling assumptions, not proved results); the PT feed can leave an insolvent maximum-leverage position healthy. | That fxUSD depegs to the witness price, pool composition remains fixed, or intervention fails. | **Smaller PT semantic mismatch confirmed; activation is conditional.** |
| Agua × Morpho | The virtual vault price is modeled without external-strategy recovery (a modelling assumption, not a proved result). Recovery below LLTV can leave a maximum-leverage position insolvent while healthy to the oracle; extra draws add shortfall one-for-one. | That Agua's current strategies are impaired, the recovery amount, or that a borrower draws before assets are restored. | **Persistent loss-insensitivity confirmed; present activation is conditional.** |
| Morini TRY carry × Morpho | A stored manual answer is modeled as independent of current recovery until an update (a modelling assumption, not a proved result). Recovery at or above LLTV protects lender principal; recovery below LLTV can be hidden at maximum leverage. | A severe TRY/fund loss, report timing, liquidation execution, or the probability of the modeled shock. | **Stale interval confirmed; conservative LLTV makes material loss a severe scenario.** |
| Spiko EUTBL and eurSAFO × Morpho | Daily stored NAV is modeled as unchanged while recovery falls (a modelling assumption, not a proved result). The proof quantifies the recovery levels below which lender loss exceeds five times borrower capital and models transfer gating that can block collateral seizure. | A fund impairment, exact oracle-report timing, approved-liquidator availability, and deployed pause state during a future event. | **High-leverage stale-NAV and seizure constraints confirmed; activation is conditional.** |

## E-Pay USD.P

Source model: [`EPay.lean`](../Dovetail/Finance/EconomicRisk/EPay.lean)  
Certificate: [`epay-usdp.json`](../protocols/economic-risks/epay-usdp.json)

For debt `D`, executable collateral value `C`, USD.P price `p`, and execution
cost `g`, the reviewed Manager's liquidator payoff is:

```text
profit = C - pD - g
liquidatable iff C < D
```

`liquidation_loses_at_peg` proves `profit < 0` from `C < D`, `p = 1`, and
`g ≥ 0`. `profitable_requires_stablecoin_discount` proves the converse economic
boundary: if an eligible liquidation is non-loss-making, then `p < 1`.
`nonnegative_iff_price_le_breakEven` proves the exact break-even price:

```text
p ≤ (C - g) / D
```

The concrete witness uses `D = 100`, `C = 95`, and zero execution cost. The
liquidator loses 5 at peg and gains 5 at a USD.P price of 0.90. These margins
are large relative to token-unit rounding, although deployed decimal conversion
still requires source/bytecode review.

The finding is structurally possible if the reviewed all-or-nothing payoff is
deployed and collateral market value falls below debt. A rational liquidator
does not protect the peg before USD.P itself absorbs enough discount. The proof
does not identify a deployed Manager matching the source.

## StableBase

Source model: [`StableBase.lean`](../Dovetail/Finance/EconomicRisk/StableBase.lean)  
Certificate: [`stablebase.json`](../protocols/economic-risks/stablebase.json)

The model uses the implemented strict activation predicate:

```text
redemption enabled iff threshold < total debt
debt after repayment = debt - repayment
borrower repayment benefit = repayment × (1 - market price)
```

`underpeg_repayment_profitable` proves positive repayment surplus whenever the
token price is below one and the repayment is positive. The result abstracts
from gas and borrower-specific opportunity cost; those can be subtracted from
the margin in a deployment analysis.

`repayment_only_path_stays_bootstrap` is the central persistence theorem. If
initial debt is at or below the threshold and the final debt is no greater than
initial debt, redemptions remain disabled. `incentive_moves_away_from_threshold`
connects the two facts for a repayment no larger than borrower debt: repayment
is profitable, final debt is nonnegative and lower, and redemption remains off.
The exact witness starts at 4.9 million debt, repays 100,000 tokens bought at
$0.90, realizes a $10,000 gross benefit, and moves debt to 4.8 million.

This proves a self-reinforcing direction, not an absorbing state of the full
protocol. Sufficient new borrowing can raise debt above five million. A formal
claim that the system can *never* escape would require a demand/game model that
rules out that borrowing; the evidence does not justify that stronger claim.

## JuiceDollar bridges

Source model: [`JuiceDollar.lean`](../Dovetail/Finance/EconomicRisk/JuiceDollar.lean)  
Certificate: [`juicedollar.json`](../protocols/economic-risks/juicedollar.json)

For healthy reserve `H`, impaired reserve `I`, impaired-asset price `p`, and
cross-redemption quantity `q`, the atomic path has net state:

```text
healthy reserve  = H - q
impaired reserve = I + q
JUSD claims      = unchanged
```

Execution requires all three capacity checks represented by `feasible`:

```text
q ≤ healthy reserve
q ≤ healthy bridge minted accounting
q ≤ impaired bridge mint headroom
```

`reserve_loss_equals_profit` proves:

```text
reserve value before - reserve value after = (1 - p)q
```

The right side is also the arbitrageur's gross profit. The transfer is therefore
not an accounting artifact: the common token lets a depositor replace `q` units
of healthy backing with `q` units of impaired backing while keeping aggregate
claims constant. `first_mover_can_drain_healthy` proves complete healthy-reserve
removal when healthy minted accounting and impaired headroom both cover `H`.

The 100-unit witness at `p = 0.50` removes all 100 healthy units, adds 100
impaired units, leaves 100 claims, and transfers 50 of market value. The result
is contingent on transaction ordering and emergency response. It confirms the
first-mover allocation path but does not prove that governance cannot halt minting
before an arbitrage transaction lands.

## Goldfinch Senior Pool

Source model: [`Goldfinch.lean`](../Dovetail/Finance/EconomicRisk/Goldfinch.lean)  
Certificate: [`goldfinch.json`](../protocols/economic-risks/goldfinch.json)

The source ordering under review is:

```text
price ended epoch at stored sharePrice
reserve USDC and burn liquidated FIDU
assess loan and calculate writedown
reduce sharePrice over remaining FIDU supply
```

Let total pre-checkpoint shares be `T`, queued/liquidated shares `q`, stored
price `P`, and an economically accrued but unapplied loss `L`. Loss-first pricing
would pay queued shares `q(P - L/T)`. Checkpoint-first pricing pays `qP` and then
reduces residual price to `P - L/(T-q)`.

`exit_transfer_eq` proves the exact avoided loss:

```text
checkpoint-first payout - loss-first payout = qL/T
```

For `0 < q < T` and `L > 0`, `exiting_cohort_avoids_loss` proves this transfer
is positive. `residual_holders_absorb_transfer` proves the reduction in residual
aggregate value is the same amount, and `remaining_price_strictly_lower` proves
the post-checkpoint residual price is strictly below loss-first price.

The exact witness uses `T = 100`, `q = 20`, `P = 1`, and `L = 10`. Queued
holders receive 20 instead of 18; their avoided loss is 2. Residual price becomes
0.875 instead of 0.90. The proof requires enough cash to allocate the modeled
queued payout. `zero_cash_blocks_positive_queue` proves why the sampled on-chain
state with zero available USDC had no immediate positive payout through this
path.

This is the strongest of the six mechanism findings. Its economic consequence
follows deterministically when an ended epoch, available cash, and an unapplied
positive writedown coincide. A complete deployment proof still needs the proxy's
current implementation, exact integer/fee behavior, portfolio token enumeration,
and a reachable on-chain state satisfying those simultaneous conditions.

## Clearpool Dynamic

Source model: [`Clearpool.lean`](../Dovetail/Finance/EconomicRisk/Clearpool.lean)  
Certificate: [`clearpool.json`](../protocols/economic-risks/clearpool.json)

For debt `D`, lender claims `S`, warning threshold `h`, and withdrawal `W`, the
model writes the warning condition without division:

```text
warning iff h(S - W) ≤ D
liquid cash = S - D
```

Starting below warning, choose:

```text
W = S - D/h
```

`trigger_is_feasible` proves `0 ≤ W ≤ S-D` when `0 < D`, `0 < h ≤ 1`, and
`D < hS`. `trigger_reaches_warning` proves this withdrawal places the pool on
the warning boundary. The remaining liquid cash is exactly:

```text
D(1-h)/h
```

At the documented 85% target and 99% warning threshold,
`target_utilization_exact` proves:

```text
withdrawal needed = 14S/99       ≈ 14.1414% of initial claims
cash remaining    = 17S/1980     ≈ 0.8586% of initial claims
```

`solvent_borrower_can_be_warned` includes an arbitrary external net-worth value
at least as large as debt and still proves the same utilization warning, because
the contract predicate does not contain that balance-sheet variable.

The formal result is a lender-triggered **warning**, not a lender-triggered final
default. Default additionally requires the borrower to fail to cure within the
grace period. The first-mover loss transfer also becomes monetary only if the
borrower ultimately repays less than par or the auction clears below par. The
stronger wording should therefore remain conditional.

## Wildcat V2

Source model: [`Wildcat.lean`](../Dovetail/Finance/EconomicRisk/Wildcat.lean)  
Certificate: [`wildcat.json`](../protocols/economic-risks/wildcat.json)

Let market supply be `S`, reserve ratio `r < 1`, and current assets exactly
`rS`. A funded withdrawal `x` burns its market tokens and becomes a fully
reserved unclaimed withdrawal. Required post-withdrawal liquidity is:

```text
x + r(S - x)
```

`shortfall_eq` proves that required liquidity exceeds initial assets by:

```text
(1-r)x
```

`fundedAtMinimum` requires a nonnegative ratio below one, positive `x`, and
`x` no greater than either initial reserve assets or supply. Under these actual
funding preconditions, `positive_withdrawal_causes_delinquency` proves immediate
delinquency. `cure_exact` proves a borrower deposit of `(1-r)x` restores equality.

The witness uses `r = 20%`, `S = 100`, and `x = 1`. Assets are 20, required
liquidity becomes 20.8, and the cure is 0.8. If a lender retains 49 units and a
10% penalty applies for one modeled year, its linear additional claim is 4.9.
`retained_balance_earns_penalty` makes the required condition explicit: rate,
penalized duration, and retained balance must all be positive.

The withdrawal-induced delinquency is unconditional once the market sits at the
minimum and the withdrawal is funded. Penalty extraction is not. A borrower that
cures before the grace interval prevents positive penalized duration, and a
borrower that eventually defaults may never pay the accrued claim. This supports
a monitoring/griefing and disclosure concern more strongly than a profit exploit.

## Maple syrupUSDC × Morpho and Euler

Source model: [`MapleMorpho.lean`](../Dovetail/Finance/EconomicRisk/MapleMorpho.lean)  
Certificate: [`maple-morpho.json`](../protocols/economic-risks/maple-morpho.json)

The model distinguishes Maple's gross ERC-4626 price from the impairment-aware
exit price:

```text
oracle price = gross assets / shares
exit price   = (gross assets - unrealized losses) / shares
```

`price_gap_eq` proves that the difference is unrealized loss per share.
`collateral_gap_eq` proves that a Morpho position's overstatement is its pro-rata
share of the impairment. At displayed maximum leverage, the shortfall is
positive once:

```text
unrealized losses > (1 - LLTV) × gross assets
```

`oracle_accepts_exit_insolvent_debt` then proves that some debt within the
displayed borrow limit, which Morpho's oracle accepts, exceeds exit collateral
value. The 20%
impairment, 91.5% LLTV witness supports 91.5 debt against collateral realizing
80, leaving 11.5 of signed shortfall.

## USD3 × Pendle × Morpho

Source model: [`Usd3PendleMorpho.lean`](../Dovetail/Finance/EconomicRisk/Usd3PendleMorpho.lean)  
Certificate: [`usd3-pendle-morpho.json`](../protocols/economic-risks/usd3-pendle-morpho.json)

For gross USD3 assets `A`, junior buffer `B`, and write-off `W` with
`B < W < A`, senior recovery is:

```text
q = (A - W) / (A - B)
1 - q = (W - B) / (A - B)
```

`senior_loss_eq_residual_writeoff` proves the second identity.
`direct_price_gap_before_report` proves that the pre-report direct-oracle gap is
the stored price multiplied by that residual senior loss fraction.

For the Pendle path, the model represents one PT as `1 / PYIndex` units of SY
and the impaired SY value as `PYIndex × q`. `pt_redemption_tracks_usd3_recovery`
proves that the index cancels and PT redemption value is `q`. The cached,
nondecreasing index fixes quantity but cannot preserve USDC value through
negative USD3 yield.

The deployed oracle abstraction contains only its time discount, so by
construction changing recovery does not change this price. This is a modelling
assumption, not a certified result: `time_only_oracle_is_recovery_invariant`
only restates the definition. At maximum displayed leverage, if:

```text
recovery < LLTV × time discount
```

`pt_oracle_can_hide_redemption_insolvency` proves that debt is not above the
oracle borrow limit while signed economic shortfall is positive.
`additional_draw_increases_shortfall_one_for_one` proves that an extra stale
draw increases that shortfall by exactly the draw amount.

The owner-incentive model floors residual collateral equity at zero to
represent non-recourse abandonment. For a position that is solvent before the
draw, `max_draw_payoff_eq_stale_value_gap` proves that drawing to the displayed
limit changes owner payoff by exactly:

```text
collateral × (LLTV × oracle price - fair recovery price)
```

This amount is strictly positive whenever fair recovery is below the stale
displayed borrowing value. The theorem excludes interest, transaction costs,
reputation, common ownership, off-chain recourse, intervention, and limited
market liquidity; the dated position model measures those deployment inputs
separately.

The normalized witness uses assets 100, buffer 8, write-off 40, 86% LLTV, and a
94-cent PT oracle. Senior recovery is `15/23`, or about 65.22%. One hundred PT
supports 80.84 debt but realizes about 65.22, leaving about 15.62 of shortfall
without breaching the displayed limit.

## sUSDv × Vesper × 3Jane × Morpho

Source model: [`SusdvMorpho.lean`](../Dovetail/Finance/EconomicRisk/SusdvMorpho.lean)  
Certificate: [`susdv-morpho.json`](../protocols/economic-risks/susdv-morpho.json)

The model separates the reported wrapper price from fee-adjusted reserve
recovery:

```text
oracle value   = collateral × reported price
recovery value = collateral × recovery price × (1 - exit fee)
shortfall      = debt - recovery value
```

The modeled oracle reads only the reported price, so by construction an
upstream loss does not change it before it is reported. This is a modelling
assumption, not a certified result: `reported_price_is_recovery_invariant` only
restates the definition. At maximum reported leverage,
`hidden_shortfall_at_reported_limit` proves positive economic shortfall when
fee-adjusted recovery falls below the LLTV-scaled oracle value.
`additional_draw_increases_shortfall_one_for_one` proves the opportunistic
borrower step.

The normalized witness uses a reported price of one, 75% reserve recovery, a
0.10% exit fee, 96.5% LLTV, 100 collateral units, and 94 debt. The oracle still
marks 100 and permits 96.5 debt, while realizable collateral is 74.925. The
witness's signed shortfall is 19.075 and a further 2.5 draw raises it to 21.575.
A separate live review bounded the upstream allocation, both borrower positions,
msUSD price, and reproducible reserve liquidity. That report and its dated data
are not included in this repository, so those observations are not verified here.

## ynRWAx × Euler

Source model: [`YnrwaxEuler.lean`](../Dovetail/Finance/EconomicRisk/YnrwaxEuler.lean)  
Certificate: [`ynrwax-euler.json`](../protocols/economic-risks/ynrwax-euler.json)

The deployed Euler route values ynRWAx through its ERC-4626
`convertToAssets` accounting conversion. The model separates that answer from
the price a liquidator or lender can realize:

```text
oracle collateral value   = collateral × accounting price
recovery collateral value = collateral × recovery price
shortfall                 = debt - recovery collateral value
```

`hidden_insolvency_at_liquidation_limit` proves that a position exactly at the
liquidation limit remains unflagged while it has positive economic shortfall
whenever recovery is below the liquidation-LTV-scaled accounting price.
`discounted_acquisition_is_profitable` proves the corresponding acquisition
incentive below the borrow-LTV-scaled price. At maximum borrowing,
`acquisition_profit_equals_lender_shortfall_at_limit` proves that the new
owner's gross acquisition surplus and the lender's recovery shortfall are the
same quantity in the model.

The liquidation result is distinct. For debt `D`, accounting price `O`,
recovery price `R`, and maximum liquidation discount `d`, the modeled market
proceeds from the full quote are:

```text
D × R / ((1-d) × O)
```

`liquidation_unprofitable_below_discounted_oracle` proves that those proceeds
are below `D` whenever `R < (1-d)O`. Thus a 5% oracle discount cannot induce a
rational liquidator when realizable value is more than 5% below accounting
value, even though Euler reports the account as liquidatable.

The dated witness uses an accounting price of 1.096788 USDC, a direct Curve
marginal price of 0.65886, 75% borrow LTV, 80% liquidation LTV, and a 5%
maximum liquidation discount. One hundred collateral units support 82.2591
USDC of debt but recover 65.886 at that marginal price, a 16.3731 shortfall.
A separate deployment review evaluated individual accounts, on-chain
`checkLiquidation` quotes, pool depth, and maturity recovery scenarios. That
report and its dated data are not included in this repository, so its
current-account observations are not verified here. This proof does not treat a
thin marginal quote as the final redemption value.

## fxSAVE × Pendle × Morpho

Source model: [`FxsavePendleMorpho.lean`](../Dovetail/Finance/EconomicRisk/FxsavePendleMorpho.lean)  
Certificate: [`fxsave-pendle-morpho.json`](../protocols/economic-risks/fxsave-pendle-morpho.json)

For fxSP holdings `F` of fxUSD, `U` of USDC, share supply `S`, and prices `p`
and `u`, the model uses the deployed NAV form:

```text
fxSP NAV = (F × p + U × u) / S
```

`nav_loss_eq` proves that a move in fxUSD price from `p₀` to `p₁` changes NAV
by exactly:

```text
F(p₀ - p₁) / S
```

The deployed direct-market control is modeled as the fxSP-per-fxSAVE ERC-4626
conversion multiplied by current fxSP NAV. The PT feed model contains only time,
so by construction it does not change with fxUSD price. Both are modelling
assumptions, not certified results: `direct_feed_tracks_pool_nav` and
`pt_oracle_is_fxusd_price_invariant` only restate the definitions.

If fxSP fair value falls below `LLTV × time discount`,
`pt_oracle_can_hide_fxsp_insolvency` proves that a maximum-leverage position is
within its displayed borrow limit while its signed economic shortfall is
positive. An additional stale draw increases shortfall one-for-one.

The witness places 98 of 100 pool units in fxUSD, prices fxUSD at 0.80, uses a
0.99 time feed, and applies 91.5% LLTV. The PT supports 90.585 debt while its
fxSP redemption is worth 80.4, leaving 10.185 of shortfall.

## Agua Global Carry Vault × Morpho

Source model: [`AguaMorpho.lean`](../Dovetail/Finance/EconomicRisk/AguaMorpho.lean)  
Certificate: [`agua-morpho.json`](../protocols/economic-risks/agua-morpho.json)

The virtual share-price model depends on an accrued factor and omits external
strategy recovery, so by construction changing recovery alone cannot change
this oracle input. This is a modelling assumption, not a certified result:
`virtual_price_is_recovery_invariant` only restates the definition.

At the displayed maximum, debt is:

```text
debt = LLTV × collateral × virtual price
```

`deterministic_oracle_can_hide_strategy_loss` proves positive recovery-value
shortfall whenever recovery price is below `LLTV × virtual price`, while the
position remains at rather than above its displayed limit. Conversely,
`recovery_at_or_above_lltv_prevents_shortfall` proves the exact buffer: any
position within its borrow limit is principal-solvent when recovery is at least
the LLTV-scaled oracle value.

`pledged_collateral_is_profitable_below_limit` proves that collateral pledged
after an impairment has positive gross borrower surplus under the same
boundary. `additional_draw_increases_shortfall_one_for_one` proves the effect of
new debt on an already underwater position. The witness uses 91.5% LLTV and
80% recovery: 100 oracle units support 91.5 debt but recover 80, leaving 11.5
shortfall.

## Morini leveraged TRY carry × Morpho

Source model: [`MoriniMorpho.lean`](../Dovetail/Finance/EconomicRisk/MoriniMorpho.lean)  
Certificate: [`morini-morpho.json`](../protocols/economic-risks/morini-morpho.json)

The model represents the interval between manual reports by a stored answer
that does not read current fund recovery. This is a modelling assumption, not a
certified result: `stale_price_is_recovery_invariant` only restates the
definition.
`stale_oracle_hides_shortfall_below_lltv` proves that a maximally levered
position remains within its displayed limit while recovery below LLTV creates
positive lender shortfall.

`lltv_buffer_absorbs_loss` proves the practical counter-boundary. For
nonnegative collateral and debt within the displayed limit, recovery at or
above LLTV prevents principal shortfall. The 62.5% deployed LLTV therefore
absorbs up to 37.5% loss for a maximum-leverage position in this abstraction.
The witness uses 50% recovery: 100 marked units support 62.5 debt and recover
50, leaving 12.5 shortfall. Additional stale borrowing increases shortfall
one-for-one once the position is underwater.

## Spiko EUTBL and eurSAFO permissioned collateral × Morpho

Source model: [`EutblMorpho.lean`](../Dovetail/Finance/EconomicRisk/EutblMorpho.lean)  
Certificate: [`eutbl-morpho.json`](../protocols/economic-risks/eutbl-morpho.json)

The model represents the interval between daily NAV reports by a stored NAV
that does not read economic recovery, so recovery can change without changing
the answer that the market reads. This is a modelling assumption, not a
certified result: `stored_nav_is_recovery_invariant` only restates the
definition. `recovery_below_lltv_creates_hidden_shortfall` proves that a
position drawn to its marked limit remains within that limit while recovery
below LLTV creates positive lender shortfall. The converse
`lltv_buffer_prevents_shortfall` proves that recovery at least as high as LLTV
absorbs principal loss for positions within the configured limit.

The deployed EUTBL 96.5% LLTV leaves 3.5% borrower capital at the limit.
`five_to_one_loss_boundary` proves that recovery below 79% makes lender
shortfall exceed five times that remaining capital. The concrete 25%
impairment witness uses 100 marked units, 96.5 debt, 75 recovery, 21.5
shortfall, and 3.5 borrower capital; shortfall exceeds six times capital.

The deployed eurSAFO 94.5% LLTV leaves 5.5% borrower capital at the limit.
`eurSafo_five_to_one_loss_boundary` proves that recovery below 67% makes lender
shortfall exceed five times capital. Its 50% recovery witness uses 100 marked
units, 94.5 debt, 50 recovery, 44.5 shortfall, and 5.5 borrower capital;
shortfall exceeds eight times capital. These are algebraic stress boundaries,
not forecasts of either fund's recovery.

The Boolean reachability model captures the token-transfer preconditions.
`paused_token_blocks_seizure` proves that a token pause disables seizure for
all recipients. `unapproved_receiver_blocks_seizure` proves that an ordinary
unapproved liquidation caller cannot receive collateral even while transfers
are active. The same transfer-gating source appears in both reviewed deployed
implementations. These are reachability results; the model does not claim that
no approved liquidator exists or that a pause causes permanent NAV loss.

## Verification

Each manifest can be checked separately:

```sh
python3 scripts/resource_limited_run.py -- \
  python3 scripts/dovetail.py check protocols/economic-risks/goldfinch.json --model-only
```

Replace `goldfinch.json` with another manifest in `protocols/economic-risks/`,
including `agua-morpho.json`, `morini-morpho.json`, `eutbl-morpho.json`, and
`ynrwax-euler.json`. The production umbrella imports every model, and
`Audit.lean` prints the axiom dependencies of the combined certificates.
