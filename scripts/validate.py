#!/usr/bin/env python3
"""Portable full validation: run under the pinned Lean toolchain (see README)."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

def command(args, log=None):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if log:
        (ROOT/log).write_text(result.stdout)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
    print('Passed: ' + ' '.join(args))
    return result.stdout

command([sys.executable, 'stress/generate_certificates.py'])
actual = json.loads(command(['node','stress/suite.js']))
expected = json.loads((ROOT/'stress/results.json').read_text())
if actual != expected:
    raise SystemExit('Exploration results differ from the recorded run.')
command(['lake','build'], 'build-output.txt')
command(['lake','env','lean','Audit.lean'], 'audit-output.txt')
command(['lake','env','lean','Catalog.lean'], 'catalog-output.txt')
print((ROOT/'audit-output.txt').read_text().splitlines()[-1])
print('All 20 topics, finite certificate regeneration, named references, build and axiom audit passed.')
