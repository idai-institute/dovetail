"""Executable mathematical witnesses and independently bannable deployment contracts."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]


class FrontierTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / '.lake/build/bin/frontier-demo')], cwd=ROOT,
                                capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_complementary_allocation_and_pivot_prices(self):
        out = self.demo['allocation']['truthful']
        self.assertEqual(out['owners'], [1, 2])
        self.assertEqual(out['payments'], ['0', '4', '4'])
        self.assertEqual(out['true_utilities'], ['0', '2', '2'])
        self.assertEqual(self.demo['allocation']['enumerated_assignments'], 16)

    def test_coalition_boundary(self):
        out = self.demo['allocation']['colluding']
        self.assertEqual(out['owners'], [1, 2])
        self.assertEqual(out['payments'], ['0', '0', '0'])
        self.assertEqual(out['true_utilities'], ['0', '6', '6'])

    def test_incorrect_solver_breaks_truthfulness(self):
        self.assertEqual(self.demo['allocation']['greedy_truthful_utility'], '0')
        self.assertEqual(self.demo['allocation']['greedy_lying_utility'], '2')

    def test_exact_sampler_and_neighbor(self):
        privacy = self.demo['privacy']
        self.assertEqual(privacy['scores'], [3, 3, 6])
        self.assertEqual(privacy['exact_ticket_counts'], [8, 8, 64])
        self.assertEqual(privacy['neighbor_ticket_counts'], [4, 16, 32])
        self.assertEqual(privacy['gentle_tuning'], [17, 16])

    def policy(self, manifest, claim, packages, banned=None):
        args = [sys.executable, 'scripts/dovetail.py', 'check', 'protocols/' + manifest + '.json',
                '--json', '--strict-assumptions', '--claim', claim]
        for package in packages:
            args += ['--allow-package', package]
        if banned:
            args += ['--ban-assumption', banned]
        return subprocess.run(args, cwd=ROOT, capture_output=True, text=True)

    def test_registered_contracts_accept_and_reject_independently(self):
        cases = [
            ('combinatorial-auction', 'allocation/deployed-report-DSIC',
             ['verified-sealed-resource-service', 'quasilinear-bundle-values'],
             ['implementation/verified-allocation-and-payment', 'economics/quasilinear-no-externalities']),
            ('private-selection', 'privacy/deployed-adaptive-transcript',
             ['exact-hidden-randomness', 'persistent-private-query-service'],
             ['sampling/exact-private-randomness', 'execution/budgeted-complete-public-view']),
            ('reliable-broadcast-integration', 'broadcast/generic-local-program-agreement',
             ['authenticated-session-network', 'durable-honest-processes'],
             ['network/authenticated-session-transitions', 'processors/local-program-persistent-commit']),
        ]
        for manifest, claim, packages, dependencies in cases:
            with self.subTest(manifest=manifest, policy='allowed'):
                result = self.policy(manifest, claim, packages)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            for banned in dependencies:
                with self.subTest(manifest=manifest, policy='banned', premise=banned):
                    result = self.policy(manifest, claim, packages, banned)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(banned, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
