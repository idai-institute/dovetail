#!/usr/bin/env python3
"""Regenerate the 13 finite certificates from cached exploratory graph states.

The graph and this generator are untrusted. Lean checks every positive certificate
against FiniteSystems.lean's transition function and predicate. Negative certificates
must pass BadPrefix, including every transition and an actual unsafe state.
"""
import argparse
from collections import deque
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CONFIG = {
    'token_ring': ('TokenRing', 'RingState', 'ringNext', 'ringSafe', ['token', 'inside', 'done']),
    'cas_increment': ('CAS', 'CounterState', 'counterNext true', 'counterSafe', ['mem', 'pc', 'read', 'ret']),
    'split_increment': ('LostUpdate', 'CounterState', 'counterNext false', 'counterSafe', ['mem', 'pc', 'read', 'ret']),
    'two_pc': ('TwoPC', 'CommitState', 'commitNext false', 'commitSafe', ['p', 'decision', 'crashed']),
    'two_pc_timeout': ('TwoPCTimeout', 'CommitState', 'commitNext true', 'commitSafe', ['p', 'decision', 'crashed']),
    'atomic_rpc': ('AtomicRPC', 'RPCState', 'rpcNext true', 'rpcSafe', ['seen', 'effects', 'pending']),
    'split_rpc': ('SplitRPC', 'RPCState', 'rpcNext false', 'rpcSafe', ['seen', 'effects', 'pending']),
    'g_counter': ('GCounter', 'GCounterState', 'gCounterNext', 'gCounterSafe', ['v', 'inc']),
    'tls_records': ('TLSRecords', 'RecordState', 'recordNext', 'recordSafe', ['next', 'closed', 'accepted']),
    'local_early_data': ('EarlyDataReplay', 'EarlyState', 'earlyNext false', 'earlySafe', ['seen', 'effects']),
    'global_early_data': ('EarlyDataDedup', 'EarlyState', 'earlyNext true', 'earlySafe', ['seen', 'effects']),
    'tee_rollback': ('TEERollback', 'WalletState', 'walletNext false', 'walletSafe', ['balance', 'version', 'external', 'receipts']),
    'tee_atomic_store': ('TEEDurable', 'WalletState', 'walletNext true', 'walletSafe', ['balance', 'version', 'external', 'receipts']),
}

def lean(value):
    if isinstance(value, bool):
        return str(value).lower()
    if isinstance(value, (int, str)):
        return json.dumps(value)
    if isinstance(value, list):
        return '[' + ', '.join(map(lean, value)) + ']'
    raise TypeError(type(value))

def bad_path(graph):
    start = graph['initial']
    adjacency = [[] for _ in graph['states']]
    for edge in graph['edges']:
        adjacency[edge['from']].append(edge['to'])
    parent, queue = {start: None}, deque([start])
    while queue:
        node = queue.popleft()
        if not graph['safe'][node]:
            path = []
            while node is not None:
                path.append(node)
                node = parent[node]
            return path[::-1]
        for target in adjacency[node]:
            if target not in parent:
                parent[target] = node
                queue.append(target)
    raise ValueError('No candidate bad prefix')

def render(graph):
    name, state_type, successor, safe, fields = CONFIG[graph['name']]
    def state(index):
        return '⟨' + ', '.join(lean(graph['states'][index][f]) for f in fields) + '⟩'
    states = ',\n  '.join(state(i) for i in range(len(graph['states'])))
    result = f'''import Dovetail.Examples.FiniteSystems

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Dovetail.Examples.{name}
open FiniteSystems

def machine : ExplicitMachine {state_type} :=
  ⟨{state(graph['initial'])}, {successor}⟩

def certificateStates : List {state_type} := [
  {states}]

'''
    if graph['expectedSafe']:
        result += f'''/-- Kernel-checked against the Lean transition function and state predicate. -/
theorem certificate : machine.check certificateStates {safe} = true := by decide

theorem all_executions {{ρ : Trace {state_type}}}
    (hρ : Temporal.Execution (· = machine.initial) machine.Step ρ) :
    Temporal.Always (fun s => {safe} s = true) ρ :=
  machine.safety_of_check certificate hρ

theorem all_arena_strategies (θ : machine.arena.Types)
    (σ : machine.arena.Profile) (η : machine.arena.Environment) (time : ℕ) :
    ∀ h ∈ (machine.arena.run θ σ η time).support,
      {safe} (History.current h) = true :=
  machine.arena_safe certificate θ σ η time
'''
    else:
        path = ',\n  '.join(state(i) for i in bad_path(graph))
        result += f'''def counterexample : List {state_type} := [
  {path}]

/-- A concrete bad prefix checked against the actual Lean transitions. -/
theorem counterexample_valid : machine.BadPrefix {safe} counterexample := by decide
'''
    result += f'\nend Dovetail.Examples.{name}\n\n'
    return ROOT / 'Dovetail' / 'Examples' / f'{name}.lean', result

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='Write generated Lean files; default is comparison only.')
    args = parser.parse_args()
    failures = []
    graphs = json.loads((ROOT / 'stress' / 'graphs.json').read_text())
    for graph in graphs:
        path, source = render(graph)
        if args.write:
            path.write_text(source)
        elif path.read_text() != source:
            failures.append(str(path.relative_to(ROOT)))
    if failures:
        raise SystemExit('Generated source differs: ' + ', '.join(failures))
    print(f'{len(graphs)} finite certificate files ' + ('generated.' if args.write else 'match.'))
