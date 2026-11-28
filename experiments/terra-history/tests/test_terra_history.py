#!/usr/bin/env python3
"""Offline regression checks for the historical projection and extracted panel."""
import json
import math
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import terra_history as t


class SDKArithmetic(unittest.TestCase):
    def test_signed_bankers_rounding(self):
        for sign in [1, -1]:
            self.assertEqual(t.mul(sign, t.SCALE // 2), 0)
            self.assertEqual(t.mul(sign * 3, t.SCALE // 2), sign * 2)
            self.assertEqual(t.mul(sign * 5, t.SCALE // 2), sign * 2)
            self.assertEqual(t.quo(sign * 3, 2 * t.SCALE), sign * 2)
        self.assertEqual(t.trunc_div(-5, 2), -2)

    def test_quote_two_stage_rounding(self):
        # keep: A quotient just above the half-even tie is first truncated by SDK
        # Quo, then rounds DOWN. One rational round-to-nearest would round up.
        a, b = t.SCALE + 1, 2 * t.SCALE * t.SCALE + 1
        self.assertEqual(t.quo(a, b), 0)
        self.assertGreater(2 * a * t.SCALE, b)

    def test_decimal_inputs_and_overflow(self):
        self.assertEqual(t.dec('0.000000000000000001'), 1)
        with self.assertRaises(TypeError):
            t.dec(0.1)
        with self.assertRaises(ValueError):
            t.dec('0.0000000000000000001')
        with self.assertRaises(OverflowError):
            t.mul(1 << 316, t.SCALE)
        with self.assertRaises(ZeroDivisionError):
            t.quo(t.SCALE, 0)

    def test_dust_moves_to_oracle_reward(self):
        self.assertEqual(t.settle(t.dec('2.2'), t.dec('0.4')), (1, 1))
        self.assertEqual(t.settle(t.dec('1.2'), t.dec('0.4')), (0, 1))

    def test_fee_split_total_property(self):
        rng = random.Random(20220507)
        for _ in range(1000):
            gross = rng.randrange(10**45)
            fee = rng.randrange(gross + 1)
            self.assertEqual(sum(t.settle(gross, fee)), gross // t.SCALE)


class MarketProjection(unittest.TestCase):
    def setUp(self):
        self.p = t.Parameters(t.dec(100_000_000), 36, t.dec('0.005'))
        self.o = t.Oracle(t.dec(10), t.dec(5))
        self.s = t.Market(10_000_000, 2_000_000, 10_000_000, 2_000_000)

    def test_gross_issuance_includes_fees(self):
        out, q, error = t.execute(self.s, 10_000_000, 'uusd', 'uluna', self.p, self.o)
        self.assertIsNone(error)
        self.assertEqual(q.gross, t.dec(1_000_000))
        self.assertEqual(out.luna_supply - self.s.luna_supply, 1_000_000)
        self.assertLess(q.trader, 1_000_000)
        self.assertEqual(out.oracle_luna, q.rewards)
        self.assertEqual(out.delta, t.dec(5_000_000))
        self.assertEqual(out.ust_supply, 0)

    def test_reverse_uses_net_delta_and_preserves_balances(self):
        out, q, error = t.execute(self.s, 1_000_000, 'uluna', 'uusd', self.p, self.o)
        self.assertIsNone(error)
        self.assertEqual(out.delta, -self.o.convert(q.net, 'uusd', 'usdr'))
        self.assertNotEqual(out.delta, -t.dec(5_000_000))
        self.assertEqual(out.ust_supply - self.s.ust_supply, q.trader + q.rewards)
        self.assertEqual(out.luna_supply, self.s.luna_supply - 1_000_000)
        self.assertEqual(out.trader_ust, self.s.trader_ust + q.trader)

    def test_imbalance_and_minimum_fee(self):
        normal = t.quote(1_000_000, 'uusd', 'uluna', 0, self.p, self.o)
        stressed = t.quote(1_000_000, 'uusd', 'uluna', t.dec(50_000_000), self.p, self.o)
        self.assertEqual(normal.gross, stressed.gross)
        self.assertLess(stressed.trader, normal.trader)
        self.assertGreaterEqual(normal.spread, self.p.minimum_spread)

    def test_block_recovery_signed_and_halt(self):
        p = t.Parameters(self.p.base_pool, 2, 0)
        for delta in [5, -5]:
            s = t.replace(self.s, delta=delta)
            self.assertEqual(t.recover(s, p).delta, 3 if delta > 0 else -3)
        halted = t.replace(self.s, delta=t.dec(100), halted=True)
        self.assertEqual(t.recover(halted, p), halted)
        self.assertEqual(t.execute(halted, 1, 'uusd', 'uluna', p, self.o)[0], halted)

    def test_zero_output_fork_is_not_retroactive(self):
        state = t.replace(self.s, height=t.DISABLE_HEIGHT)
        disabled = t.disable_fork(state, self.p, patch_loaded=True)
        self.assertEqual(disabled.minimum_spread, t.SCALE)
        self.assertEqual(t.disable_fork(state, self.p, patch_loaded=False), self.p)
        self.assertEqual(t.disable_fork(state, self.p, patch_loaded=True, chain_id='other'), self.p)
        old, q, error = t.execute(state, 10_000_000, 'uusd', 'uluna', disabled, self.o)
        self.assertIsNone(error)
        self.assertEqual(q.trader, 0)
        self.assertGreater(old.oracle_luna, 0)
        new, q, error = t.execute(state, 10_000_000, 'uusd', 'uluna', disabled, self.o, patch_loaded=True)
        self.assertEqual(new, state)
        self.assertIsNone(q)
        self.assertIn('zero return', error)

    def test_rejected_transaction_does_not_change_delta_or_supply(self):
        for amount, offer, ask, oracle in [
            (11_000_000, 'uusd', 'uluna', self.o),
            (10, 'uusd', 'uusd', self.o),
            (10, 'uusd', 'uluna', t.Oracle(0, t.dec(5))),
        ]:
            out, q, error = t.execute(self.s, amount, offer, ask, self.p, oracle)
            self.assertEqual(out, self.s)
            self.assertIsNone(q)
            self.assertIsNotNone(error)


class HistoricalPanel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.panel = json.loads((ROOT / 'tests/fixtures/terra/may2022.json').read_text())

    def test_archive_pin_coverage_and_missing_day(self):
        p = self.panel
        self.assertEqual(p['provenance']['archive_sha256'],
                         'c93dc664f88bcce947ce300049990b70e249837d51313a371765b0a8b7bbf4b3')
        self.assertEqual(len(p['hourly']), 192)
        self.assertEqual(sum(d['native_swaps'] for d in p['daily']), 235710)
        meta = p['provenance']['files']['native_swaps/ust_luna_swaps_run.parquet']
        self.assertEqual(meta['first_2022_timestamp'], '2022-05-07T00:00:43Z')
        self.assertEqual(meta['last_2022_timestamp'], '2022-05-13T01:58:49Z')
        self.assertNotIn('ust_ftx_usd_low', p['daily'][0])

    def test_historical_magnitudes_and_fee_importance(self):
        days = {r['date']: r for r in t.diagnostic_report(self.panel)['daily']}
        self.assertTrue(1.8e9 < days['2022-05-11']['luna_minted_in_ust_swaps'] < 1.9e9)
        self.assertTrue(0.34 < days['2022-05-11']['oracle_rewards_fraction'] < 0.35)
        self.assertTrue(6.6e12 < days['2022-05-13']['luna_minted_in_ust_swaps'] < 6.8e12)
        self.assertTrue(1.5e9 < days['2022-05-13']['anchor_deposits_last_ust'] < 1.6e9)

    def test_daily_hourly_and_cohort_reconciliation(self):
        for index, day in enumerate(self.panel['daily']):
            hours = self.panel['hourly'][index*24:(index+1)*24]
            for key in ['ust_burned', 'luna_to_traders', 'luna_to_oracle_rewards', 'anchor_withdraw_ust']:
                self.assertEqual(day[key], math.fsum(h[key] for h in hours))
        for action in ['deposit', 'withdraw']:
            from_days = math.fsum(d['anchor_' + action + '_ust'] for d in self.panel['daily'])
            from_cohorts = math.fsum(c[action + '_ust'] for c in self.panel['cohorts'].values())
            self.assertAlmostEqual(from_days / from_cohorts, 1, places=14)

    def test_no_wallet_identifiers_in_derivative(self):
        self.assertNotIn('terra1', json.dumps(self.panel))

    def test_wrong_archive_rejected_before_parquet_import(self):
        import tempfile
        import import_terra_history as importer
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / 'wrong.zip'
            archive.write_bytes(b'not the pinned archive')
            with self.assertRaisesRegex(ValueError, 'SHA-256 mismatch'):
                importer.build_panel(archive)


if __name__ == '__main__':
    unittest.main()
