"""Compiled outcomes, incentive boundaries and independently bannable contracts."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]


class CostSharingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([str(ROOT / '.lake/build/bin/cost-sharing-demo')],
                                cwd=ROOT, capture_output=True, text=True, check=True)
        cls.demo = json.loads(result.stdout)

    def test_overlapping_resource_cost_recovery(self):
        out = self.demo['infrastructure']
        self.assertEqual(out['served'], [0, 1, 2])
        self.assertEqual(out['payments'], ['3', '6', '3', '0'])
        self.assertEqual(out['utilities'], ['4', '0', '2', '0'])
        self.assertEqual(sum(map(Fraction, out['payments'])), Fraction(out['cost']))

    def test_malicious_withdrawal_is_not_a_profitable_deviation(self):
        self.assertEqual(self.demo['withdrawal']['served'], [0])
        self.assertEqual(self.demo['withdrawal']['utilities'], ['1', '0', '0', '0'])

    def test_side_payments_change_the_coalition_payoff_model(self):
        truth = list(map(Fraction, self.demo['subscription_truth']['utilities']))
        attack = list(map(Fraction, self.demo['subscription_attack']['utilities']))
        transfers = list(map(Fraction, self.demo['side_transfers']))
        self.assertEqual(sum(transfers), 0)
        self.assertLess(attack[2], truth[2])
        for i in (0, 2):
            self.assertGreater(attack[i] + transfers[i], truth[i])

    def test_exact_welfare_optimality_is_not_claimed(self):
        self.assertEqual(self.demo['welfare_loss']['served'], [])
        self.assertEqual(self.demo['feasible_alternative_welfare'], '1')

    def test_truncated_elimination_breaks_truthfulness(self):
        self.assertEqual(self.demo['one_pass_truthful_utility'], '-1')
        self.assertEqual(self.demo['one_pass_abstaining_utility'], '0')

    def test_fixed_type_guarantee_differs_from_ex_ante_insurance(self):
        self.assertEqual(self.demo['ex_ante_honest'], ['1', '1'])
        self.assertEqual(self.demo['ex_ante_attack'], ['2', '2'])

    def policy(self, banned=None):
        args = [sys.executable, 'scripts/dovetail.py', 'check', 'protocols/shared-infrastructure.json',
                '--json', '--strict-assumptions', '--claim', 'coalitions/deployed-expected-Pareto-resistance',
                '--allow-package', 'authenticated-shared-infrastructure',
                '--allow-package', 'excludable-service-no-side-transfers']
        if banned:
            args += ['--ban-assumption', banned]
        return subprocess.run(args, cwd=ROOT, capture_output=True, text=True)

    def test_joint_contracts_are_accepted(self):
        result = self.policy()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report['requirement_count'], 29)

    def test_each_semantic_premise_is_independently_required(self):
        for premise in ['admission/fixed-authenticated-outsiders', 'execution/verified-cost-sharing',
                        'economics/excludable-value-without-side-transfers']:
            with self.subTest(premise=premise):
                result = self.policy(premise)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(premise, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
