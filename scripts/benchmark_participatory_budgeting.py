#!/usr/bin/env python3
"""Reproducible compiled budgeting/settlement timings, with an optional old binary.

Run through resource_limited_run.py. These are local measurements, not a proof
of elapsed-time bounds. The measured process includes JSON and full settlement.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import platform
import random
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]


def fixtures():
    rng = random.Random(20260922)
    for n, m in [(6, 8), (8, 8)]:
        yield f'approval-{n}x{m}', dict(budget=4, costs=[1]*m,
                                       scores=[[rng.randrange(2) for _ in range(m)] for _ in range(n)]), True
    yield 'approval-1000x100-unanimous', dict(budget=20, costs=[1]*100,
                                            scores=[[1]*100 for _ in range(1000)]), False
    yield 'approval-250x80-variable-cost', dict(budget=80, costs=[rng.randrange(0, 10) for _ in range(80)],
                                              scores=[[int(rng.random() < .2) for _ in range(80)]
                                                      for _ in range(250)]), False
    yield 'scores-100x6-large', dict(budget=3, costs=[1]*6,
                                    scores=[[10**15]*6 for _ in range(100)]), False
    yield 'scores-12x12-variable', dict(budget=12, costs=[rng.randrange(1, 6) for _ in range(12)],
                                       scores=[[rng.randrange(20) for _ in range(12)] for _ in range(12)]), False


def run(executable, payload, timeout, repeats):
    samples, answer = [], None
    for _ in range(repeats):
        start = time.perf_counter()
        try:
            process = subprocess.run([str(executable)], input=payload+'\n', text=True,
                                     capture_output=True, check=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return dict(status='timeout', timeout_seconds=timeout), None
        samples.append(time.perf_counter()-start)
        current = json.loads(process.stdout)
        if answer is not None and current != answer:
            raise AssertionError('Nondeterministic benchmark output')
        answer = current
    return dict(status='ok', seconds=samples, median_seconds=statistics.median(samples)), answer


def verify(case, answer):
    chosen, costs, budget = set(answer['selected']), case['costs'], case['budget']
    assert answer['paid'] == answer['selected']
    assert len(chosen) == len(answer['selected']) and all(0 <= p < len(costs) for p in chosen)
    spent = sum(costs[p] for p in chosen)
    assert spent <= budget and answer['cash'] + spent == budget
    assert all(spent+c > budget for p, c in enumerate(costs) if p not in chosen)
    assert answer['credits'] == [c if p in chosen else 0 for p, c in enumerate(costs)]
    assert answer['retry_accepted'] == [False]*len(costs)
    assert answer['calls'] == len(costs)+1


def digest_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, default=ROOT/'.lake/build/bin/participatory-budgeting-demo')
    parser.add_argument('--baseline', type=Path, help='Old compiled binary; measured only on the two small fixtures')
    parser.add_argument('--baseline-revision', default=None)
    parser.add_argument('--repeats', type=int, default=3)
    parser.add_argument('--timeout', type=float, default=45)
    parser.add_argument('--output', type=Path, default=ROOT/'review/budgeting-performance.json')
    args = parser.parse_args()
    if args.repeats < 1 or args.timeout <= 0:
        parser.error('repeats and timeout must be positive')
    spec = importlib.util.spec_from_file_location('budgeting_reference', ROOT/'tests/test_participatory_budgeting.py')
    reference = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reference)
    report = dict(platform=platform.platform(), toolchain=(ROOT/'lean-toolchain').read_text().strip(),
                  binary_sha256=digest_file(args.binary),
                  measured='Fresh process: JSON parsing, allocation, full settlement and output; wall seconds.',
                  scope='Local benchmark, not a machine-time proof or independently administered evaluation.',
                  cases=[])
    if args.baseline:
        report['baseline'] = dict(revision=args.baseline_revision, binary_sha256=digest_file(args.baseline))
    for label, case, compare in fixtures():
        payload = json.dumps(case, separators=(',', ':'))
        current, answer = run(args.binary, payload, args.timeout, args.repeats)
        row = dict(name=label, voters=len(case['scores']), projects=len(case['costs']),
                   budget=case['budget'], maximum_score=max(v for r in case['scores'] for v in r),
                   input_sha256=hashlib.sha256(payload.encode()).hexdigest(), current=current)
        if answer is None:
            raise RuntimeError(f'Current allocator timed out: {label}')
        verify(case, answer)
        row['selected'] = answer['selected']
        if compare:
            mask = sum(1 << p for p in answer['selected'])
            assert not list(reference.violations(case, mask))
            row['fairness_crosscheck'] = 'All coalitions and project bundles'
        elif 'unanimous' in label or label == 'scores-100x6-large':
            assert answer['selected'] == list(range(case['budget']))
            row['fairness_crosscheck'] = 'Independently known unanimous optimum'
        elif label.startswith('approval'):
            expected = reference.approval_reference(case)
            assert answer['selected'] == reference.members(expected, len(case['costs']))
            row['fairness_crosscheck'] = 'Independent exact-rational algorithm reference; universal FJR proved in Lean'
        else:
            row['fairness_crosscheck'] = 'Universal Lean theorem; settlement/feasibility/exhaustiveness checked here'
        if args.baseline and compare:
            previous, old_answer = run(args.baseline, payload, min(10, args.timeout), args.repeats)
            row['baseline'] = previous
            if old_answer:
                verify(case, old_answer)
                assert not list(reference.violations(case, sum(1 << p for p in old_answer['selected'])))
                row['speedup'] = previous['median_seconds']/current['median_seconds']
        report['cases'].append(row)
        print(f"{label}: {current['median_seconds']:.3f}s", flush=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(args.output)


if __name__ == '__main__':
    main()
