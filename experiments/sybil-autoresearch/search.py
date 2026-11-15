#!/usr/bin/env python3
"""Autonomous research loop: propose -> falsify -> score -> keep/discard -> log.

Two proposal sources share one harness (domain.py) and one log (results.tsv):

  table   counterexample-guided local search over count-indexed share tables
          (the Moulin family that SybilCertificate.lean can certify), with
          random restarts. Every counterexample found is cached and replayed
          against later candidates first (CEGIS), so most proposals die cheaply.
  module  a free-form Python file defining `mechanism(bids) -> [(served, pay)]`
          (what an LLM agent writes when following program.md). It is scored
          by the same harness but can only be certified after it is expressed
          in a family that has a Lean interpreter.

Examples:
  python3 search.py table --iters 3000 --extra-cost 0
  python3 search.py table --sweep-costs 0 1 2 3 4 6
  python3 search.py exhaustive --extra-cost 0        # ground truth for small spaces
  python3 search.py module candidates/my_idea.py
"""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import random
import sys
import time
from pathlib import Path

import domain as d

HERE = Path(__file__).resolve().parent
LOG = HERE / 'results.tsv'
BEST = HERE / 'best.json'
COALITION_BEST = HERE / 'best-coalition.json'
TABLE_LEN = d.M_OTHERS + d.K_ALIASES  # population sizes the falsifier can reach


def log(row: dict) -> None:
    new = not LOG.exists()
    with LOG.open('a') as f:
        if new:
            f.write('time\tsource\tcandidate\textra_cost\tstatus\tefficiency\tsurplus\tnote\n')
        f.write('\t'.join(str(row.get(k, '')) for k in
                          ('time', 'source', 'candidate', 'extra_cost', 'status',
                           'efficiency', 'surplus', 'note')) + '\n')


def record_row(source: str, candidate: str, r: dict) -> dict:
    cx = r.get('reason')
    note = '' if cx is None else f"{cx.kind}: v={cx.v} others={cx.others} aliases={cx.aliases} gain={cx.gain}"
    return {'time': time.strftime('%Y-%m-%dT%H:%M:%S'), 'source': source, 'candidate': candidate,
            'extra_cost': r['extra_cost'], 'status': r['status'],
            'efficiency': f"{r['efficiency']:.4f}" if 'efficiency' in r else '',
            'surplus': f"{r['surplus']:.3f}" if 'surplus' in r else '', 'note': note}


def objective(r: dict) -> tuple[float, float]:
    """Maximize efficiency, then minimize surplus within the same constraints."""
    return r['efficiency'], -r['surplus']


def save_best(extra_cost: int, r: dict, *, coalition: bool = False) -> None:
    path = COALITION_BEST if coalition else BEST
    best = json.loads(path.read_text()) if path.exists() else {}
    key = str(extra_cost)
    if key not in best or objective(r) > objective(best[key]):
        best[key] = {'table': r['table'], 'efficiency': r['efficiency'], 'surplus': r['surplus']}
        path.write_text(json.dumps(best, indent=2, sort_keys=True) + '\n')


# --------------------------------------------------------------------------

def random_table(rng: random.Random) -> list[int]:
    # Start inside the no-deficit region s * share(s) >= C, otherwise uniform.
    return [rng.randint(-(-d.C // s), d.VMAX) for s in range(1, TABLE_LEN + 1)]


def mutate(table: list[int], rng: random.Random) -> list[int]:
    t = list(table)
    for _ in range(rng.choice((1, 1, 2))):
        i = rng.randrange(len(t))
        t[i] = min(d.VMAX, max(0, t[i] + rng.choice((-3, -2, -1, -1, 1, 1, 2, 3))))
    return t


def table_search(extra_cost: int, iters: int, seed: int, coalition: bool, verbose: bool) -> dict | None:
    rng = random.Random(seed)
    cache: list = []
    seen: dict[tuple, dict] = {}
    best: dict | None = None
    current = None

    def score(t):
        key = tuple(t)
        if key not in seen:
            r = d.evaluate(d.moulin(t), extra_cost, coalition=coalition, cache=cache)
            seen[key] = r
            log(record_row('table-search-coalition' if coalition else 'table-search', json.dumps(t), r))
        return seen[key]

    stale = 0
    for step in range(iters):
        if current is None or stale > 60:
            current, stale = random_table(rng), 0
            r = score(current)
            if r['status'] != 'pass':
                current = None
                continue
        proposal = mutate(current, rng)
        r = score(proposal)
        if r['status'] == 'pass' and objective(r) >= objective(seen[tuple(current)]):
            improved = objective(r) > objective(seen[tuple(current)])
            current, stale = proposal, 0 if improved else stale + 1
        else:
            stale += 1
        top = seen[tuple(current)] if current else None
        if top and top['status'] == 'pass' and (best is None or objective(top) > objective(best)):
            best = top
            if verbose:
                print(f"[cost={extra_cost}] step {step}: new best {best['table']} "
                      f"eff={best['efficiency']:.4f} surplus={best['surplus']:.3f} "
                      f"(cached attacks: {len(cache)})", flush=True)
    if best:
        save_best(extra_cost, best, coalition=coalition)
    return best


def exhaustive(extra_cost: int, coalition: bool) -> list[dict]:
    """Ground truth over every table with values in 0..VMAX (no pruning by
    assumption: deficit is checked, not assumed)."""
    cache: list = []
    passing = []
    for t in itertools.product(range(d.VMAX + 1), repeat=TABLE_LEN):
        r = d.evaluate(d.moulin(t), extra_cost, coalition=coalition, cache=cache)
        if r['status'] == 'pass':
            passing.append(r)
    passing.sort(key=objective, reverse=True)
    return passing


def load_module(path: Path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if hasattr(mod, 'TABLE'):
        return d.moulin(mod.TABLE)
    mech = getattr(mod, 'mechanism', None)
    if not callable(mech):
        raise ValueError(f'{path}: define TABLE or a callable mechanism(bids)')
    return mech


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='mode', required=True)
    t = sub.add_parser('table')
    t.add_argument('--iters', type=int, default=3000)
    t.add_argument('--seed', type=int, default=0)
    t.add_argument('--extra-cost', type=int, default=0)
    t.add_argument('--sweep-costs', type=int, nargs='*')
    t.add_argument('--coalition', action='store_true')
    e = sub.add_parser('exhaustive')
    e.add_argument('--extra-cost', type=int, default=0)
    e.add_argument('--coalition', action='store_true')
    m = sub.add_parser('module')
    m.add_argument('path', type=Path)
    m.add_argument('--extra-cost', type=int, default=0)
    m.add_argument('--coalition', action='store_true')
    args = ap.parse_args()

    if args.mode == 'table':
        costs = args.sweep_costs if args.sweep_costs else [args.extra_cost]
        for c in costs:
            best = table_search(c, args.iters, args.seed, args.coalition, verbose=True)
            print(f"extra_cost={c}: best {best['table'] if best else None} "
                  f"eff={best['efficiency']:.4f}" if best else f"extra_cost={c}: nothing passed")
    elif args.mode == 'exhaustive':
        passing = exhaustive(args.extra_cost, args.coalition)
        print(f"{len(passing)} tables pass; top 5:")
        for r in passing[:5]:
            print(f"  {r['table']} eff={r['efficiency']:.4f} surplus={r['surplus']:.3f}")
    else:
        r = d.evaluate(load_module(args.path), args.extra_cost, coalition=args.coalition)
        log(record_row('module-coalition' if args.coalition else 'module', args.path.name, r))
        print(json.dumps({k: (str(v) if k == 'reason' else v) for k, v in r.items()}, indent=2))
        if r['status'] == 'pass' and r['table']:
            save_best(args.extra_cost, r, coalition=args.coalition)
    return 0


if __name__ == '__main__':
    sys.exit(main())
