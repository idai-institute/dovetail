#!/usr/bin/env python3
"""Terra market-module arithmetic and historical diagnostics, not a price oracle.

Amounts are integer microcoins; SDK decimals are integers scaled by 10**18.
The quote follows Terra Core v0.5.18 and its Cosmos SDK fork. See
docs/TERRA_HISTORY.md for source pins, omissions, and proof boundaries.
No network access or third-party dependencies are needed for this module.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path

SCALE = 10**18
DISABLE_HEIGHT = 7_607_790

def dec(value: str | int) -> int:
    """Parse an exact SDK decimal; deliberately refuse binary floats."""
    if not isinstance(value, (str, int)):
        raise TypeError('SDK decimals must be strings or integers')
    from fractions import Fraction
    scaled = Fraction(str(value)) * SCALE
    if scaled.denominator != 1:
        raise ValueError('more than 18 decimal places')
    return checked(scaled.numerator)

def checked(value: int) -> int:
    # keep: SDK maxBitLen=256 and DecimalPrecisionBits=60.
    if abs(value).bit_length() > 316:
        raise OverflowError('SDK Dec overflow')
    return value

def trunc_div(a: int, b: int) -> int:
    if not b:
        raise ZeroDivisionError('SDK decimal division by zero')
    return (-1 if (a < 0) != (b < 0) else 1) * (abs(a) // abs(b))

def chop_round(value: int) -> int:
    q, r = divmod(abs(value), SCALE)
    if 2 * r > SCALE or (2 * r == SCALE and q % 2):
        q += 1
    return checked(-q if value < 0 else q)

def mul(a: int, b: int) -> int:
    return chop_round(a * b)

def quo(a: int, b: int) -> int:
    # keep: Match SDK Quo's TWO operations, including truncation before rounding.
    return chop_round(trunc_div(a * SCALE * SCALE, b))

def settle(gross: int, fee: int) -> tuple[int, int]:
    """Trader microcoins and oracle-reward microcoins, including net dust."""
    if not 0 <= fee <= gross:
        raise ValueError('require 0 <= fee <= gross')
    trader, dust = divmod(gross - fee, SCALE)
    rewards = (fee + dust) // SCALE
    if (trader + rewards).bit_length() > 256:
        raise OverflowError('SDK coin overflow')
    return trader, rewards

@dataclass(frozen=True)
class Parameters:
    base_pool: int  # keep: SDK decimal microSDR, NOT spendable cash
    recovery_period: int
    minimum_spread: int

    def __post_init__(self):
        if self.base_pool <= 0 or self.recovery_period <= 0:
            raise ValueError('positive base pool and recovery period required')
        if not 0 <= self.minimum_spread <= SCALE:
            raise ValueError('minimum spread outside [0,1]')

@dataclass(frozen=True)
class Oracle:
    # keep: microdenom per microLUNA == whole denom per whole LUNA.
    ust_per_luna: int
    sdr_per_luna: int

    def rate(self, denom: str) -> int:
        rates = {'uusd': self.ust_per_luna, 'usdr': self.sdr_per_luna, 'uluna': SCALE}
        if denom not in rates or rates[denom] <= 0:
            raise ValueError('no effective oracle price')
        return rates[denom]

    def convert(self, amount: int, offer: str, ask: str) -> int:
        if offer == ask:
            return amount
        result = quo(mul(amount, self.rate(ask)), self.rate(offer))
        if result <= 0:
            raise ValueError('nonpositive internal swap')
        return result

@dataclass(frozen=True)
class Quote:
    gross: int
    spread: int
    net: int
    trader: int
    rewards: int
    delta_change: int

def quote(amount: int, offer: str, ask: str, delta: int,
          params: Parameters, oracle: Oracle) -> Quote:
    """Both UST/LUNA directions; Terra/Terra Tobin-tax swaps are out of scope."""
    if amount <= 0 or {offer, ask} != {'uusd', 'uluna'}:
        raise ValueError('positive UST/LUNA offer required')
    if amount.bit_length() > 256:
        raise OverflowError('SDK offer coin overflow')
    amount_dec = checked(amount * SCALE)
    base_offer = oracle.convert(amount_dec, offer, 'usdr')
    # keep: Core converts THROUGH SDR, even when an algebraic cancellation exists.
    gross = oracle.convert(base_offer, 'usdr', ask)
    cp = mul(params.base_pool, params.base_pool)
    terra_pool = checked(params.base_pool + delta)
    if terra_pool <= 0:
        raise ValueError('nonpositive virtual Terra pool')
    luna_pool = quo(cp, terra_pool)
    offer_pool, ask_pool = ((terra_pool, luna_pool) if offer == 'uusd'
                            else (luna_pool, terra_pool))
    ask_base = checked(ask_pool - quo(cp, checked(offer_pool + base_offer)))
    spread = max(quo(checked(base_offer - ask_base), base_offer), params.minimum_spread)
    fee = mul(spread, gross) if spread > 0 else 0
    trader, rewards = settle(gross, fee)
    net = gross - fee
    # keep: UST->LUNA changes delta by gross offer; reverse uses NET UST output.
    change = (base_offer if offer == 'uusd' else
              -oracle.convert(net, 'uusd', 'usdr'))
    return Quote(gross, spread, net, trader, rewards, change)

@dataclass(frozen=True)
class Market:
    ust_supply: int
    luna_supply: int
    trader_ust: int
    trader_luna: int
    oracle_ust: int = 0
    oracle_luna: int = 0
    delta: int = 0
    height: int = 0
    halted: bool = False

def recover(state: Market, params: Parameters) -> Market:
    """One executed end-block recovery. Halting is not a price recovery."""
    if state.halted:
        return state
    return replace(state, delta=checked(state.delta - trunc_div(state.delta, params.recovery_period)))

def disable_fork(state: Market, params: Parameters, *, patch_loaded: bool,
                 chain_id: str = 'columbus-5') -> Parameters:
    """v0.5.20 BeginBlocker at exactly 7607790, not retroactive to May 7."""
    if patch_loaded and chain_id == 'columbus-5' and state.height == DISABLE_HEIGHT:
        return replace(params, minimum_spread=SCALE)
    return params

def execute(state: Market, amount: int, offer: str, ask: str,
            params: Parameters, oracle: Oracle, *, patch_loaded: bool = False,
            chain_id: str = 'columbus-5') -> tuple[Market, Quote | None, str | None]:
    """Atomic market-subsystem transaction: rejection leaves this state intact.

    Cosmos gas/ante fees, module permissions, consensus and other accounts are
    outside this projection; a failed real transaction can still pay gas.
    """
    if state.halted:
        return state, None, 'chain halted'
    if min(state.ust_supply, state.luna_supply, state.trader_ust, state.trader_luna,
           state.oracle_ust, state.oracle_luna) < 0:
        return state, None, 'invalid negative state'
    try:
        q = quote(amount, offer, ask, state.delta, params, oracle)
        if (patch_loaded and chain_id == 'columbus-5' and
                state.height >= DISABLE_HEIGHT and q.trader == 0):
            return state, None, 'zero return disabled at fork'
        offered_supply = state.ust_supply if offer == 'uusd' else state.luna_supply
        available = state.trader_ust if offer == 'uusd' else state.trader_luna
        if amount > available or amount > offered_supply:
            return state, None, 'insufficient offer balance'
        minted = q.trader + q.rewards
        if offer == 'uusd':
            out = replace(state, ust_supply=state.ust_supply - amount,
                          luna_supply=state.luna_supply + minted,
                          trader_ust=state.trader_ust - amount,
                          trader_luna=state.trader_luna + q.trader,
                          oracle_luna=state.oracle_luna + q.rewards,
                          delta=checked(state.delta + q.delta_change))
        else:
            out = replace(state, luna_supply=state.luna_supply - amount,
                          ust_supply=state.ust_supply + minted,
                          trader_luna=state.trader_luna - amount,
                          trader_ust=state.trader_ust + q.trader,
                          oracle_ust=state.oracle_ust + q.rewards,
                          delta=checked(state.delta + q.delta_change))
        return out, q, None
    except (ValueError, ZeroDivisionError, OverflowError) as error:
        return state, None, str(error)

def diagnostic_report(panel: dict) -> dict:
    """Observational accounting only; observed prices are NOT simulated outputs."""
    daily = panel['daily']
    rows = []
    for day in daily:
        trader = day['luna_to_traders']
        fees = day['luna_to_oracle_rewards']
        gross = trader + fees
        rows.append({
            'date': day['date'], 'native_swaps': day['native_swaps'],
            'ust_burned': day['ust_burned'], 'luna_minted_in_ust_swaps': gross,
            'oracle_rewards_fraction': fees / gross if gross else None,
            'anchor_deposits_last_ust': day.get('anchor_deposits_last_ust'),
            'ust_ftx_usd_low': day.get('ust_ftx_usd_low'),
            'luna_ftx_usd_low': day.get('luna_ftx_usd_low'),
            'luna_supply_last_reconstructed': day.get('luna_supply_last_reconstructed'),
            'hypothetical_mark_pnl_usd': day['hypothetical_mark_pnl_usd'],
            'positive_mark_swap_fraction': (day['positive_mark_swaps'] / day['priced_swaps']
                                             if day['priced_swaps'] else None),
        })
    return {'schema': 1, 'kind': 'historical_accounting_diagnostic',
            'dataset_sha256': panel['provenance']['archive_sha256'],
            'scope': 'UTC days [2022-05-06, 2022-05-14); UST->LUNA events only',
            'cautions': [
                'Observed prices, withdrawals and supply are inputs, not predictions.',
                'Supply is reconstructed from broader native-swap logs; not an independent validation target.',
                'Mark P&L uses same-minute FTX prices, not executed sales; no slippage, gas or latency.',
                'Zero event counts mean no rows in the extract, not certified absence of chain activity.',
                'No full oracle, virtual-delta, parameter-activation or order-book history is shipped.',
                'Floating-point research extracts cannot certify integer-microcoin chain replay.',
            ], 'daily': rows, 'cohorts': panel['cohorts']}

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--panel', type=Path,
                        default=Path(__file__).resolve().parents[1] / 'tests/fixtures/terra/may2022.json')
    args = parser.parse_args()
    print(json.dumps(diagnostic_report(json.loads(args.panel.read_text())), indent=2, allow_nan=False))

if __name__ == '__main__':
    main()
