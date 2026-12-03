"""Independent subset specification, finite oracle and compiled settlement checks.

These finite checks supplement the symbolic Lean proofs; they are not external
review or evidence of strategic truthfulness.
"""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]


def members(mask, size):
    return [i for i in range(size) if mask & (1 << i)]


def tables(case):
    n, m = len(case['scores']), len(case['costs'])
    costs = [sum(case['costs'][p] for p in members(T, m)) for T in range(1 << m)]
    values = [[sum(row[p] for p in members(T, m)) for T in range(1 << m)]
              for row in case['scores']]
    return n, m, costs, values


def score_reference(case):
    n, m, costs, values = tables(case)
    remaining, chosen = (1 << n) - 1, 0
    while remaining:
        best = (-1, 0, 0)
        for T in range(1 << m):
            for pivot in range(n):
                level = values[pivot][T]
                voters = [i for i in members(remaining, n) if level <= values[i][T]]
                if voters and n * costs[T] <= len(voters) * case['budget'] and level > best[0]:
                    best = level, sum(1 << i for i in voters), T
        # keep: An independent exhaustive coalition search checks global maximality;
        # it imposes no expectation about which equally good coalition is used.
        optimum = max(min(values[i][T] for i in members(S, n))
                      for S in range(1, 1 << n) if S & remaining == S
                      for T in range(1 << m)
                      if n * costs[T] <= S.bit_count() * case['budget'])
        assert best[0] == optimum
        chosen |= best[2]
        remaining &= ~best[1]
    return complete(case, chosen)


def complete(case, chosen):
    for p, _ in enumerate(case['costs']):
        proposed = chosen | (1 << p)
        if sum(c for q, c in enumerate(case['costs']) if proposed & (1 << q)) <= case['budget']:
            chosen = proposed
    return chosen


def approval_reference(case):
    n, m = len(case['scores']), len(case['costs'])
    balance, utility, chosen = [Fraction(case['budget'])]*n, [0]*n, 0
    for level in range(m, 0, -1):
        while True:
            for p, cost in enumerate(case['costs']):
                if chosen & (1 << p):
                    continue
                cap = [balance[i] / (level-utility[i])
                       if row[p] and utility[i] < level else Fraction(0)
                       for i, row in enumerate(case['scores'])]
                price = n*cost
                if sum(cap) < price:
                    continue
                for i in range(n):
                    charged = min(cap[i], price)
                    balance[i] -= charged
                    price -= charged
                    utility[i] += case['scores'][i][p]
                assert price == 0
                chosen |= 1 << p
                break
            else:
                break
    return complete(case, chosen)


def reference(case):
    if all(v <= 1 for row in case['scores'] for v in row):
        return approval_reference(case)
    return score_reference(case)


def violations(case, chosen):
    n, m, costs, values = tables(case)
    if costs[chosen] > case['budget']:
        yield 'budget'
    for p in range(m):
        if not chosen & (1 << p) and costs[chosen | (1 << p)] <= case['budget']:
            yield 'exhaustiveness'
    for S in range(1, 1 << n):
        voters = members(S, n)
        for T in range(1 << m):
            if n * costs[T] <= len(voters) * case['budget']:
                beta = min(values[i][T] for i in voters)
                if all(values[i][chosen] < beta for i in voters):
                    yield ('FJR', S, T, beta)


MAJORITY = dict(budget=3, costs=[1]*4, scores=[[1, 1, 1, 0]]*2 + [[0, 0, 0, 1]])
TRUTH = dict(budget=2, costs=[1]*3, scores=[[0, 0, 0], [1, 0, 1]])
LIE = dict(budget=2, costs=[1]*3, scores=[[0, 0, 0], [0, 0, 1]])


def run_cases(cases):
    result = subprocess.run([str(ROOT / '.lake/build/bin/participatory-budgeting-demo')],
                            input=''.join(json.dumps(c)+'\n' for c in cases),
                            text=True, capture_output=True, check=True, timeout=120)
    answers = [json.loads(line) for line in result.stdout.splitlines()]
    if len(answers) != len(cases):
        raise AssertionError('One output is required for every input')
    return answers


class BudgetingTests(unittest.TestCase):
    def test_compiled_allocation_and_settlement(self):
        cases = [MAJORITY, TRUTH, LIE,
                 dict(budget=0, costs=[0, 0, 1], scores=[[0, 0, 3]]),
                 dict(budget=10, costs=[], scores=[[]]),
                 dict(budget=0, costs=[1], scores=[[10]])]
        # keep: Every 2-voter/3-project approval profile, for every budget 0..3.
        for bits in product((0, 1), repeat=6):
            cases.extend(dict(budget=b, costs=[1]*3, scores=[list(bits[:3]), list(bits[3:])])
                         for b in range(4))
        rng = random.Random(20260922)
        for _ in range(120):
            n, m = rng.randrange(1, 6), rng.randrange(0, 7)
            cases.append(dict(budget=rng.randrange(12), costs=[rng.randrange(6) for _ in range(m)],
                              scores=[[rng.randrange(2) for _ in range(m)] for _ in range(n)]))
        for _ in range(120):
            n, m = rng.randrange(1, 5), rng.randrange(0, 5)
            cases.append(dict(budget=rng.randrange(10), costs=[rng.randrange(5) for _ in range(m)],
                              scores=[[rng.randrange(4) for _ in range(m)] for _ in range(n)]))
        for case, actual in zip(cases, run_cases(cases)):
            chosen = reference(case)
            self.assertEqual(actual['selected'], members(chosen, len(case['costs'])), case)
            self.assertEqual(list(violations(case, chosen)), [], case)
            self.assertEqual(actual['paid'], actual['selected'])
            self.assertEqual(actual['credits'], [c if p in actual['paid'] else 0
                                                for p, c in enumerate(case['costs'])])
            self.assertEqual(actual['cash'] + sum(actual['credits']), case['budget'])
            self.assertEqual(actual['retry_accepted'], [False]*len(case['costs']))
            self.assertEqual(actual['calls'], len(case['costs'])+1)
        print(f'Cross-checked {len(cases)} compiled elections, all coalition/bundle pairs, and settlement ledgers')

    def test_large_domains_do_not_enumerate_coalitions_or_approval_bundles(self):
        # keep: 2^80 bundles and 2^160 coalitions are deliberately infeasible to enumerate.
        # The identical ballots give an independently known exact outcome.
        cases = [dict(budget=12, costs=[1]*80, scores=[[1]*80 for _ in range(160)]),
                 dict(budget=3, costs=[1]*6, scores=[[10**15]*6 for _ in range(100)])]
        for case, actual in zip(cases, run_cases(cases)):
            self.assertEqual(actual['selected'], list(range(case['budget'])))
            self.assertEqual(actual['paid'], actual['selected'])
            self.assertEqual(actual['cash'], 0)

    def test_faulty_majority_rule_is_rejected(self):
        self.assertIn(('FJR', 4, 8, 1), list(violations(MAJORITY, 7)))
        self.assertTrue(reference(MAJORITY) & 8)

    def test_truthfulness_is_not_claimed(self):
        truthful, dishonest = map(reference, [TRUTH, LIE])
        self.assertEqual((truthful, dishonest), (3, 5))
        _, _, _, values = tables(TRUTH)
        self.assertEqual((values[1][truthful], values[1][dishonest]), (1, 2))

    def test_assumptions_are_independently_bannable(self):
        base = [sys.executable, 'scripts/dovetail.py', 'check', 'protocols/participatory-budgeting.json',
                '--json', '--strict-assumptions', '--claim', 'treasury/deployed-conservation',
                '--allow-package', 'atomic-durable-treasury']
        accepted = subprocess.run(base, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
        self.assertEqual(json.loads(accepted.stdout)['requirement_count'], 23)
        for name in ['treasury/initial-state', 'treasury/atomic-durable-steps']:
            rejected = subprocess.run(base + ['--ban-assumption', name], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn(name, rejected.stdout + rejected.stderr)

    def test_input_domain(self):
        cases = [dict(budget=0, costs=[1], scores=[]),
                 dict(budget=1, costs=[1, 2], scores=[[1]]),
                 dict(budget=1, costs=[-1], scores=[[1]])]
        self.assertTrue(all('error' in out for out in run_cases(cases)))


if __name__ == '__main__':
    unittest.main()
