# Terra/LUNA: historical reconstruction and conditional run argument

This package adds a source-informed market-module model and a reproducible
historical accounting panel. It does **not** establish that the exact May 2022
price path was inevitable. The executable Python projection has passing offline
tests. The Lean source is a **draft awaiting compilation and axiom audit**; none
of its proposed declarations should be counted as established Dovetail theorems.

The shared checkout was already running a whole-library validation when this
work began. Its input fingerprint includes every `.lean` file anywhere in the
checkout. Consequently the draft is stored with a `.lean.pending` extension in
an isolated experimental package. No production imports or existing validation
inputs were changed. This follows the repository's one-proof-invocation limit.

## What is modeled

| Component | Executable or mathematical treatment | Historical evidence and remaining gap |
| --- | --- | --- |
| Native UST/LUNA swaps | Both directions, SDR intermediate conversion, virtual imbalance, minimum spread, recovery per executed block | Pinned Terra Core source; oracle values, pool state and parameter activation history are not available in the extract |
| LUNA issuance and fees | Separate trader output, oracle rewards, and rounding dust | 235,710 UST-to-LUNA event rows; reverse swaps are not shipped |
| Anchor depositors | Deposit/withdraw flow panel and five account-size cohorts; formal custody-transfer projection | Epoch-state samples and account flows; aUST transfers prevent interpreting each cohort's cashflow as its full balance change |
| Arbitrageurs | Net LUNA output valued at same-minute FTX price against UST purchase value | Hypothetical mark P&L, not executed returns; order-book slippage, gas and latency are missing |
| Exchanges and liquidity providers | Observed venue prices and large Curve trades; the conditional cash-capacity argument admits arbitrary venues | No complete order books or Curve reserve/withdrawal state; no exact Curve StableSwap simulation |
| LFG/TFL and intermediaries | Separately sourced rescue chronology; capacity premise includes all outside support | Internal transfers are not additional funding; neither observed expenditure nor market cap establishes an upper bound on all possible future support |
| Oracle/validators/governance | Explicit oracle input, end-block recovery, halt flag, version-specific zero-output rejection | No proof of consensus, oracle voting, governance activation, bridge delivery, or the full Cosmos execution environment |

`scripts/terra_history.py` is a projection of protocol accounting. Market prices
and historical withdrawals are observations, not outputs of that projection.
The report must not be described as a causal price forecast, complete chain
replay, or a successful fit of a crash model.

## Historically important implementation details

The precrash baseline is [Terra Core v0.5.18,
commit 61f08cb](https://github.com/classic-terra/core/tree/61f08cb3c38854103eab39be37fbcd9b6f3be91a).
The market code's [swap calculation](https://github.com/classic-terra/core/blob/61f08cb3c38854103eab39be37fbcd9b6f3be91a/x/market/keeper/swap.go)
first converts the offer into microSDR, then converts that intermediate result
into the requested denomination. Keeping the intermediate matters for rounding.
Oracle rates are denomination units per LUNA, not the inverse.

Let `B` be the base virtual pool, `d` its Terra imbalance, and `q` an offered
UST amount converted to SDR. In ideal arithmetic, the virtual Terra pool is
`T = B + d`, the virtual LUNA pool is `B²/T`, and the virtual SDR-equivalent ask is

```
A = B²/T - B²/(T+q) = B²q / (T(T+q)).
spread = max(minimum_spread, (q-A)/q).
```

These are accounting pools; `B` is not spendable outside cash. The Python
projection implements the SDK's 18-decimal, signed half-even rounding, including
the truncation before rounding in `Quo`. End-block recovery subtracts
`trunc_toward_zero(d/recovery_period)`. Recovery moves a virtual balance, not
dollars into reserves. UST-to-LUNA increments `d` by the gross SDR offer;
LUNA-to-UST decrements it using the **net** UST output converted to SDR.

The [settlement code](https://github.com/classic-terra/core/blob/61f08cb3c38854103eab39be37fbcd9b6f3be91a/x/market/keeper/msg_server.go)
mints both the trader's net coins and the oracle module's fee coins. Its nearby
comment saying the spread is burned does not match those mint/transfer calls.
Fractional net-output dust is added to the fee before integer truncation.
With scaled gross amount `G`, fee `F`, and scale `S`, the exact integer identity is

```
trader = floor((G-F)/S)
rewards = floor((F + ((G-F) mod S))/S)
trader + rewards = floor(G/S), provided 0 <= F <= G and S > 0.
```

Proof: write `G-F = S*trader + remainder`, add `F`, and divide by `S`.
A larger fee redistributes issuance away from the trader; it does not reduce
the total gross mint at the same oracle quote. Fees still affect arbitrage
profitability and therefore whether a swap is submitted.

The shutdown is a different code regime:
[v0.5.20, commit 1302858](https://github.com/classic-terra/core/tree/1302858e753f7985ff8ed73afcd951e111af5155).
Its BeginBlocker sets the minimum spread to 100% at Columbus-5 height 7,607,790;
its swap handler rejects zero net coin output from that height. The projection
requires an explicit `patch_loaded` flag. Applying this patch retroactively
would incorrectly suppress the preceding minting spiral. A halted chain leaves
claims outstanding; it is not modeled as a restored peg. Transaction rollback
covers the projected balances, excluding ante/gas charges.

The [May 11 parameter proposal](https://classic-agora.terra.money/t/proposal-help-ust-pegging-increase-estimated-minting-capacity-to-1200m/6287)
requested a base-pool change from 50 million to 100 million SDR and a recovery
period change from 36 to 18 blocks. A proposal is not evidence of its activation
height. Parameters remain explicit inputs. Estimated daily capacity is not
implemented as a hard redemption quota.

Exact file URLs and SHA-256 hashes are in `tests/fixtures/terra/code-sources.json`.
The Python code has not been differentially checked against a running historical
Terra node, and the Lean draft does not prove refinement of the Python or Go code.

## Historical data and observed magnitudes

The derivative panel comes from Liu, Makarov and Schoar's
[Anatomy of a Run replication package, version 2](https://data.mendeley.com/datasets/j5d8n7hzdy/2),
DOI **10.17632/j5d8n7hzdy.2**. The archive is pinned by SHA-256:

```
c93dc664f88bcce947ce300049990b70e249837d51313a371765b0a8b7bbf4b3
```

The importer verifies that hash before reading any parquet data. It executes no
archive code. The resulting JSON contains 192 UTC hourly buckets for May 6–13,
daily summaries, source-file hashes, concentration statistics, and account-size
cohorts without wallet identifiers. Whole-token amounts retain the research
extract's floating-point precision; they are not exact microcoin attestations.

The 2022 native-swap extract begins **May 7 00:00:43 UTC** and ends **May 13
01:58:49 UTC**. A zero row count outside this interval does not certify that no
swaps occurred. May 6 has no FTX observations in this source, so prices remain
missing. Price-minute counts expose coverage gaps; the importer does not
interpolate. The May 13 native-swap sum is therefore a partial-day figure.

| UTC date | UST burned in extracted swaps | Gross LUNA minted | Share assigned to oracle rewards | Last observed Anchor deposits, UST |
| --- | ---: | ---: | ---: | ---: |
| May 7 | 15.21 million | 217,467 | 0.61% | 12.72 billion |
| May 9 | 181.73 million | 3.76 million | 4.41% | 7.79 billion |
| May 10 | 1.230 billion | 47.45 million | 13.35% | 5.70 billion |
| May 11 | 4.138 billion | 1.825 billion | 34.37% | 3.06 billion |
| May 12 | 1.786 billion | 197.025 billion | 16.85% | 1.88 billion |
| May 13, partial swaps | 67.81 million | 6.673 trillion | 4.95% | 1.53 billion |

These are transformations of the pinned extract, not model predictions. The
reported LUNA supply is itself reconstructed from a broader set of native-swap
logs. It is not an independent validation target, and gross UST-to-LUNA mints
need not equal net supply growth when reverse swaps burn LUNA.

The positive-arbitrage diagnostic uses
`trader_LUNA * FTX_LUNA_USD - offered_UST * FTX_UST_USD`.
Fees are already excluded from trader output. It is a same-minute hypothetical
mark, with possible within-minute look-ahead, not executable profit. Do not mix
these venue prices with cross-exchange VWAP and treat the result as a historical
fill. Positive private arbitrage returns can coexist with poor exits relative
to UST's one-dollar face value.

## Initial pressure and finite rescue

[Jump's participant report](https://jumpcrypto.com/resources/the-depegging-of-ust)
records TFL removing 150 million UST from Curve at 21:44 UTC on May 7, followed
by an 85 million UST sale at 21:57. Four further 25 million sales and a second
100 million UST withdrawal followed. Removing only UST improved pool balance
while reducing its depth; it was not proportional liquidity removal. The source
links transactions, but these events alone do not establish a unique attacker,
causal decomposition, or point of inevitable collapse.

The [commissioned J.S. Held reserve report](https://lfg.org/audit/LFG-Audit-2022-11-14.pdf)
reports roughly 80,000 BTC plus 26,281,671 USDT and 23,555,590 USDC used from LFG
reserves. It separately reports TFL's own net expenditure of $613,616,889.
Reserve transfers to intermediaries and subsequent purchases must not be counted
twice. Gross purchase turnover is not an independent outside-money injection.
The report and public extracts do not give a complete counterfactual upper bound
on additional willing buyers or future rescue funding.

Borrower liquidation, bridge transfer, Anchor withdrawal, exchange sale, native
UST burn, and reserve deployment are distinct actions. In particular, repaying
an Anchor loan can create demand for UST. This package does not mechanically
turn all collateral liquidations or withdrawals into UST selling pressure.

## Conditional inevitability: exact proposed statement and proof

For any finite set of holders, let their utility from exiting rather than waiting
increase by `advantage(others, i)`. Suppose that advantage is strictly positive
for every holder and every opposing action profile. The all-exit profile is a
**pure** Nash equilibrium, and every such equilibrium has every holder exit:
otherwise a waiting holder has a profitable
unilateral deviation. This premise captures preferences, beliefs and available
execution routes. Self-interest alone does not establish it, and the historical
panel does not identify it.

Let their requested exits total `Q` UST. For any finite execution schedule, let
`q_j >= 0` be amounts actually paid out, `p_j` realized dollars per UST, `u >= 0`
unfilled exits, and `C` an upper bound on total dollars available for final
payouts over the chosen horizon, including all net new buyers and rescue:

```
Q = sum(q_j) + u
sum(q_j * p_j) <= C
C < p_min * Q.
```

Then **`u > 0` or some realized `p_j < p_min`**. If instead all requests filled
and every price met the floor, total payouts would be at least `p_min * Q`,
contradicting the cash bound. The statement allows arbitrary matching order,
venues and division of payouts; it does not rely on a constant-product exchange.
For example, 100 UST of forced exits, an $80 total payout budget, and a $0.90
floor cannot all clear above that floor. A halt realizes the unfilled-exit branch.

The draft declarations `rational_exits`, `inevitable_impairment`, and
`rational_run_impairs_exit` encode these steps. `total_mint` and
`imbalance_reduces_quote` encode the two protocol mechanisms described above.
They currently have **no machine-checked status**. The earlier production
`Terra.lean` and `Run.lean` remain their documented illustrative abstractions;
this package does not upgrade their historical scope.

To turn this conditional argument into a historical inevitability certificate,
one still needs a justified upper bound on **all** relevant buying capacity,
holder incentive premises, full oracle/parameter state, and executable venue
liquidity. Feeding observed crashing prices into a simulation supplies none of
those premises. Consequently this work supports a mechanism-consistent account
of the collapse, not an unconditional theorem about the actual event.

## Reproduce and check

From this experimental package directory, offline runtime checks need only the
Python standard library:

```sh
python3 -B tests/test_terra_history.py
python3 -B scripts/terra_history.py
```

To rebuild the derivative panel, supply the pinned archive from the linked
dataset and an isolated Python environment with `pyarrow==19.0.1`:

```sh
python3 -B scripts/import_terra_history.py /path/to/replication.zip --output /tmp/may2022.json
cmp tests/fixtures/terra/may2022.json /tmp/may2022.json
```

The 98 MB archive and optional dependencies are not vendored. Data attribution
and licensing are in `tests/fixtures/terra/README.md`.

After the host's current proof invocation ends, the Lean draft can be compiled
outside the source-fingerprinted checkout before any production integration.
All Lean checks must use `scripts/resource_limited_run.py`; never start one
concurrently with another proof invocation. Production integration additionally
requires an explicit `Dovetail.lean` import and the repository axiom audit.
