#!/usr/bin/env python3
"""Check the experimental draft, under the repo limiter, only on an idle host.

Uses a temporary .lean file outside the checkout so no production source or
source-fingerprint input changes. It does not install a production module.
"""
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

PACKAGE = Path(__file__).resolve().parents[1]
REPO = PACKAGE.parents[1]

AUDIT = '''
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut count := 0
  let mut state : Lean.CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    if (name.toString.startsWith "Dovetail.Finance.Stablecoin.Historical." ||
        name.getRoot == `HistoricalRegressions) && !info.isUnsafe then
      let (_, next) := ((Lean.CollectAxioms.collect name).run env).run state
      state := next
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected draft axiom {ax} in {name}"
      count := count + 1
  if count == 0 then throwError "No historical draft declarations audited"
  logInfo m!"Historical draft axiom audit passed for {count} safe declarations."
'''


def other_proof_processes():
    result = subprocess.run(['ps', '-eo', 'pid=,ppid=,args='], text=True,
                            capture_output=True, check=True)
    processes = {}
    for line in result.stdout.splitlines():
        pid, parent, command = line.strip().split(maxsplit=2)
        processes[int(pid)] = (int(parent), command)
    ancestors = set()
    pid = os.getpid()
    while pid in processes and pid not in ancestors:
        ancestors.add(pid)
        pid = processes[pid][0]
    busy = []
    for pid, (_, command) in processes.items():
        if pid in ancestors:
            continue
        try:
            words = shlex.split(command)
        except ValueError:
            continue
        if any(Path(word).name in {'resource_limited_run.py', 'validate.py', 'kernel_replay.py'}
               for word in words):
            busy.append(pid)
    return busy


def main():
    if not (REPO / 'scripts/resource_limited_run.py').is_file():
        raise SystemExit('Run the installed experiments/terra-history package inside Dovetail.')
    busy = other_proof_processes()
    if busy:
        print(json.dumps({'status': 'blocked-before-proof-check',
                          'reason': 'Another proof invocation is active; AGENTS.md requires one at a time.',
                          'pids': busy}))
        return 2
    draft = (PACKAGE / 'proof/Historical.lean.pending').read_text()
    tests = (PACKAGE / 'proof/HistoricalRegressions.lean.pending').read_text()
    expected = 'import Dovetail.Finance.Stablecoin.Historical\n'
    if not tests.startswith(expected):
        raise SystemExit('Unexpected regression import; refusing to rewrite it.')
    combined = draft + '\n' + tests.removeprefix(expected) + '\n' + AUDIT
    with tempfile.TemporaryDirectory(prefix='dovetail-terra-proof-') as directory:
        source = Path(directory) / 'HistoricalDraft.lean'
        source.write_text(combined)
        command = [sys.executable, 'scripts/resource_limited_run.py', '--',
                   'lake', 'env', 'lean', '-t0', '-j1', str(source)]
        result = subprocess.run(command, cwd=REPO, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
    review = PACKAGE / 'review'
    (review / 'lean-check.txt').write_text(result.stdout)
    report = {'status': 'draft-compiled-and-axiom-audited' if result.returncode == 0 else 'draft-check-failed',
              'combined_source_sha256': hashlib.sha256(combined.encode()).hexdigest(),
              'returncode': result.returncode,
              'production_imported': False,
              'historical_premises_verified': False}
    (review / 'lean-check.json').write_text(json.dumps(report, indent=2) + '\n')
    print(result.stdout, end='')
    print(json.dumps(report))
    return result.returncode


if __name__ == '__main__':
    raise SystemExit(main())
