#!/usr/bin/env python3
"""Reproduce a small historical panel from a pinned, user-supplied archive.

Requires pyarrow (tested with 19.0.1) only for this offline import. Does not
download anything or execute archive code. See docs/TERRA_HISTORY.md.
"""
import argparse
from datetime import datetime, timedelta
import hashlib
import io
import json
import math
from pathlib import Path
import zipfile

ARCHIVE_SHA256 = 'c93dc664f88bcce947ce300049990b70e249837d51313a371765b0a8b7bbf4b3'
PREFIX = 'terra-luna-run-replication/data/'
START, STOP = datetime(2022, 5, 6), datetime(2022, 5, 14)


def build_panel(archive: Path) -> dict:
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError('archive SHA-256 mismatch; refusing unpinned data')
    import pyarrow.parquet as pq

    provenance = {'doi': '10.17632/j5d8n7hzdy.2',
                  'url': 'https://data.mendeley.com/datasets/j5d8n7hzdy/2',
                  'authors': ['Jiageng Liu', 'Igor Makarov', 'Antoinette Schoar'],
                  'archive_sha256': ARCHIVE_SHA256, 'files': {}}
    z = zipfile.ZipFile(archive)

    def read(name):
        raw = z.read(PREFIX + name)
        t = pq.read_table(io.BytesIO(raw))
        rows = t.to_pylist()
        meta = {'sha256': hashlib.sha256(raw).hexdigest(), 'rows': t.num_rows}
        if rows and isinstance(rows[0].get('time'), datetime):
            times = [r['time'] for r in rows if r['time'].year == 2022]
            if times:
                meta['first_2022_timestamp'] = min(times).isoformat() + 'Z'
                meta['last_2022_timestamp'] = max(times).isoformat() + 'Z'
        provenance['files'][name] = meta
        return rows

    # keep: Every timestamp is interpreted in UTC. Do not interpolate across gaps.
    buckets = {}
    for index in range(int((STOP - START).total_seconds() // 3600)):
        hour = START + timedelta(hours=index)
        buckets[hour] = {'time': hour.isoformat() + 'Z', 'native_swaps': 0,
                         'priced_swaps': 0, 'positive_mark_swaps': 0,
                         **{key: [] for key in ['ust_burned', 'luna_to_traders',
                            'luna_to_oracle_rewards', 'hypothetical_mark_pnl_usd',
                            'anchor_withdraw_ust', 'anchor_deposit_ust']}}

    def bucket(t):
        return buckets.get(t.replace(minute=0, second=0, microsecond=0))

    prices = {}
    for row in read('prices/ust_luna_minute_price_run.parquet'):
        t = row['time']
        b = bucket(t)
        if b is None or not all(math.isfinite(row[k]) and row[k] > 0 for k in ['UST', 'LUNA']):
            continue
        prices[t] = row
        b['price_minutes'] = b.get('price_minutes', 0) + 1
        for coin in ['ust', 'luna']:
            key = coin + '_ftx_usd_low'
            b[key] = min(b.get(key, math.inf), row[coin.upper()])
            b[coin + '_ftx_usd_last'] = row[coin.upper()]
            b['ftx_last_time'] = t.isoformat() + 'Z'

    for row in read('native_swaps/ust_luna_swaps_run.parquet'):
        b = bucket(row['time'])
        if b is None:
            continue
        if not all(math.isfinite(row[k]) and row[k] >= 0 for k in ['offer_amount', 'swap_amount', 'fee_amount']):
            raise ValueError('invalid native swap amount')
        b['native_swaps'] += 1
        for key, source in [('ust_burned', 'offer_amount'), ('luna_to_traders', 'swap_amount'),
                            ('luna_to_oracle_rewards', 'fee_amount')]:
            b[key].append(row[source])
        price = prices.get(row['time'].replace(second=0, microsecond=0))
        if price:
            pnl = row['swap_amount'] * price['LUNA'] - row['offer_amount'] * price['UST']
            b['hypothetical_mark_pnl_usd'].append(pnl)
            b['priced_swaps'] += 1
            b['positive_mark_swaps'] += int(pnl > 0)

    for row in read('native_swaps/luna_total_supply_run.parquet'):
        b = bucket(row['time'])
        if b is not None:
            b['luna_supply_last_reconstructed'] = row['luna_supply']
            b['supply_last_time'] = row['time'].isoformat() + 'Z'

    for row in read('anchor_run/epoch_state_fig10.parquet'):
        t = datetime.fromisoformat(row['time_utc'])
        b = bucket(t)
        if b is not None:
            b['anchor_deposits_last_ust'] = row['deposit_b_ust'] * 1e9
            b['anchor_last_time'] = t.isoformat() + 'Z'
            b['anchor_last_height'] = row['height']

    size_rows = read('loss/depositor_prerun_size.parquet')
    ranked = sorted((r for r in size_rows if r['prerun_aust'] is not None and r['prerun_aust'] > 0),
                    key=lambda r: (-r['prerun_aust'], r['address']))
    cohort_for = {}
    cohorts = {name: {'accounts': 0, 'prerun_aust': [], 'deposit_ust': [], 'withdraw_ust': []}
               for name in ['top_10', 'ranks_11_100', 'ranks_101_1000', 'remaining_prerun', 'no_positive_prerun']}
    for index, row in enumerate(ranked):
        name = ('top_10' if index < 10 else 'ranks_11_100' if index < 100 else
                'ranks_101_1000' if index < 1000 else 'remaining_prerun')
        cohort_for[row['address']] = name
        cohorts[name]['accounts'] += 1
        cohorts[name]['prerun_aust'].append(row['prerun_aust'])
    newcomers = set()
    for row in read('anchor_run/anchor_run_tx_cleaned.parquet'):
        b = bucket(row['time'])
        if b is None:
            continue
        action = row['action']
        if action not in ['deposit', 'withdraw'] or row['ust_vol'] < 0:
            raise ValueError('invalid Anchor event')
        b['anchor_' + action + '_ust'].append(row['ust_vol'])
        name = cohort_for.get(row['sender'], 'no_positive_prerun')
        if name == 'no_positive_prerun':
            newcomers.add(row['sender'])
        cohorts[name][action + '_ust'].append(row['ust_vol'])
    cohorts['no_positive_prerun']['accounts'] = len(newcomers)
    for c in cohorts.values():
        for key in ['prerun_aust', 'deposit_ust', 'withdraw_ust']:
            c[key] = math.fsum(c[key])
        c['net_withdraw_ust'] = c['withdraw_ust'] - c['deposit_ust']

    concentration = []
    for row in read('anchor/anchor_deposit_concentration.parquet'):
        if row['date'] == START:
            concentration.append({'date': '2022-05-06', **{k: row[k] for k in ['Top 10', 'Top 100', 'Top 1000']}})

    curve = read('curve/curve_ust_3pool_may7.parquet')
    # keep: Keep only observed large trades during the initial stress window, not
    # addresses. Pool withdrawals are a separately sourced timeline, not here.
    curve_large_trades = [{'time': r['time'].isoformat() + 'Z',
                          **{k: r[k] for k in ['sell_amount', 'taker_side_sell', 'price_native', 'quote_asset']}}
                         for r in curve if r['time'] >= datetime(2022, 5, 7, 21) and r['sell_amount'] >= 20e6]

    sums = ['native_swaps', 'priced_swaps', 'positive_mark_swaps', 'ust_burned',
            'luna_to_traders', 'luna_to_oracle_rewards', 'hypothetical_mark_pnl_usd',
            'anchor_withdraw_ust', 'anchor_deposit_ust']
    hourly = []
    for b in buckets.values():
        for key in sums:
            if isinstance(b[key], list):
                b[key] = math.fsum(b[key])
        hourly.append(b)
    daily = []
    for index in range((STOP - START).days):
        hours = hourly[index * 24:(index + 1) * 24]
        day = {'date': (START + timedelta(days=index)).date().isoformat()}
        for key in sums:
            day[key] = sum(h[key] for h in hours) if key.endswith('swaps') else math.fsum(h[key] for h in hours)
        day['price_minutes'] = sum(h.get('price_minutes', 0) for h in hours)
        for key in ['ust_ftx_usd_low', 'luna_ftx_usd_low']:
            values = [h[key] for h in hours if key in h]
            if values:
                day[key] = min(values)
        for h in hours:
            for key in ['anchor_deposits_last_ust', 'anchor_last_time', 'anchor_last_height',
                        'luna_supply_last_reconstructed', 'supply_last_time']:
                if key in h:
                    day[key] = h[key]
        daily.append(day)
    z.close()
    return {'schema': 1, 'provenance': provenance,
            'units': 'whole UST/LUNA, USD per coin, UTC; source floating-point precision',
            'price_venue': 'FTX USD spot, minute observations; no execution guarantees',
            'window': ['2022-05-06T00:00:00Z', '2022-05-14T00:00:00Z'],
            'cohort_definition': 'rank positive prerun_aust descending; window flows exclude aUST transfers',
            'concentration_percent': concentration, 'cohorts': cohorts,
            'curve_large_trades': curve_large_trades, 'daily': daily, 'hourly': hourly}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    panel = build_panel(args.archive)
    args.output.write_text(json.dumps(panel, indent=2, sort_keys=True, allow_nan=False) + '\n')


if __name__ == '__main__':
    main()
