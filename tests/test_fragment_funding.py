"""Independent rational outcomes, sampled attacks, and assumption-policy checks."""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]


def settle(needs, costs, bids):
    active = set(range(len(needs)))
    def prices():
        counts = [sum(r in needs[a] for a in active) for r in range(len(costs))]
        return [sum((F(costs[r], 1 if counts[r] < 2 else 2) for r in need), F(0))
                for need in needs]
    while True:
        charges = prices()
        next_active = {a for a in active if bids[a] >= charges[a]}
        if next_active == active:
            return active, [charges[a] if a in active else F(0) for a in range(len(needs))]
        active = next_active


def physical(workloads, costs, values, owners, fragments, bids):
    served, charges = settle(fragments, costs, bids)
    total, complete, utility = [], [], []
    for i, need in enumerate(workloads):
        aliases = [a for a in served if owners[a] == i]
        covered = set().union(*(fragments[a] for a in aliases))
        done = bool(aliases) and need <= covered
        paid = sum((charges[a] for a in aliases), F(0))
        total.append(paid)
        utility.append((values[i] if done else F(0)) - paid)
        if done:
            complete.append(i)
    return dict(served_aliases=sorted(served), completed_owners=complete,
                owner_charges=total, owner_utilities=utility,
                cost=sum((costs[r] for r in set().union(*(fragments[a] for a in served))), F(0)))


class FragmentFundingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.demo = json.loads(subprocess.check_output(
            [str(ROOT / '.lake/build/bin/fragment-funding-demo')], cwd=ROOT, text=True))

    def test_compiled_results_match_independent_rational_model(self):
        cases = [
            ('split', [{0, 1}, {0}, {1}], [12, 12], [18, 7, 7], [1, 2, 0, 0],
             [{0}, {1}, {0}, {1}], [7, 7, 9, 9]),
            ('partial', [{0, 1}, {0}, {1}], [12, 12], [18, 7, 7], [1, 2, 0, 0],
             [{0}, {1}, {0}, {1}], [7, 7, 0, 9]),
            ('clones', [{0}, {0}, {0}], [12], [12, 3, 3], [1, 2, 0, 0],
             [{0}] * 4, [3, 3, 12, 12])]
        for name, *args in cases:
            expected = physical(*args)
            actual = self.demo[name]
            for key in ('owner_charges', 'owner_utilities'):
                actual[key] = list(map(F, actual[key]))
            actual['cost'] = F(actual['cost'])
            self.assertEqual(actual, expected, name)
            self.assertGreaterEqual(sum(actual['owner_charges']), actual['cost'])

    def test_checked_attack_boundaries(self):
        self.assertEqual(F(self.demo['equal_split_truth_charge']), 12)
        self.assertEqual(F(self.demo['equal_split_clone_charge']), 6)
        self.assertEqual(F(self.demo['invented_demands_truth_utility']), F(1, 4))
        self.assertEqual(F(self.demo['invented_demands_attack_utility']), F(3, 4))

    def test_seeded_fragment_attacks_and_correlated_lotteries(self):
        # keep: Supplementary independent search, not the universal mathematical proof.
        rng = random.Random(20260921)
        for _ in range(100):
            workloads = [{r for r in range(3) if rng.randrange(2)} for _ in range(3)]
            costs = [rng.randrange(5) for _ in range(3)]
            values = [F(rng.randrange(17), 2) for _ in range(3)]
            coalition = set(rng.sample(range(3), rng.randrange(1, 4)))
            baseline = physical(workloads, costs, values, list(range(3)), workloads, values)['owner_utilities']
            outcomes = []
            for _ in range(20):
                owners = [i for i in range(3) if i not in coalition]
                fragments = [workloads[i] for i in owners]
                bids = [values[i] for i in owners]
                for _ in range(rng.randrange(9)):
                    i = rng.choice(sorted(coalition))
                    owners.append(i)
                    fragments.append({r for r in workloads[i] if rng.randrange(2)})
                    bids.append(F(rng.randrange(-2, 21), 2))
                out = physical(workloads, costs, values, owners, fragments, bids)
                self.assertGreaterEqual(sum(out['owner_charges']), out['cost'])
                outcomes.append(out['owner_utilities'])
            def profitable(payoff, baseline=baseline, coalition=coalition):
                return (all(payoff[i] >= baseline[i] for i in coalition) and
                        any(payoff[i] > baseline[i] for i in coalition))
            self.assertFalse(any(map(profitable, outcomes)))
            for left, right in combinations(outcomes, 2):
                self.assertFalse(profitable([(x + y) / 2 for x, y in zip(left, right)]))

    def policy(self, banned=None):
        args = [sys.executable, 'scripts/dovetail.py', 'check', 'protocols/fragment-funding.json',
                '--json', '--strict-assumptions', '--claim', 'aliases/deployed-expected-Pareto-resistance',
                '--allow-package', 'fixed-workload-fragments', '--allow-package', 'atomic-fragment-service',
                '--allow-package', 'complete-workload-no-transfers']
        if banned:
            args += ['--ban-assumption', banned]
        return subprocess.run(args, cwd=ROOT, capture_output=True, text=True)

    def test_joint_contracts_accepted(self):
        result = self.policy()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(result.stdout)['requirement_count'], 24)

    def test_every_contract_independently_bannable(self):
        for premise in ['registration/fragments-of-fixed-workloads', 'admission/unchanged-truthful-outsiders',
                        'execution/verified-fragment-settlement', 'economics/complete-value-minus-all-owned-charges']:
            with self.subTest(premise=premise):
                result = self.policy(premise)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(premise, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
