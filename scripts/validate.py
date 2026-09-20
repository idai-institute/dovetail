#!/usr/bin/env python3
"""Portable full validation: run under the pinned Lean toolchain (see README)."""
import json
import importlib.util
import tempfile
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

# Every production module must be reachable by the audited umbrella.
imports = set((ROOT/'Dovetail.lean').read_text().splitlines())
modules = {'import ' + str(p.relative_to(ROOT).with_suffix('')).replace('/', '.')
           for p in (ROOT/'Dovetail').rglob('*.lean')}
missing = modules - imports
if missing:
    raise SystemExit('Unaudited library modules: ' + ', '.join(sorted(missing)))
print(f'Passed: umbrella covers all {len(modules)} library modules')

spec = importlib.util.spec_from_file_location('catalog_generator', ROOT/'scripts/make_catalog.py')
generator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(generator)
with tempfile.TemporaryDirectory() as directory:
    temporary = Path(directory)
    (temporary/'stress').mkdir()
    (temporary/'stress/results.json').write_bytes((ROOT/'stress/results.json').read_bytes())
    generator.ROOT = temporary
    generator.generate()
    for path in ['Catalog.lean', 'stress/coverage.json']:
        if (temporary/path).read_bytes() != (ROOT/path).read_bytes():
            raise SystemExit(f'{path} is stale; run python3 scripts/make_catalog.py')
print('Passed: catalog regeneration matches')
command([sys.executable, 'stress/generate_certificates.py'])
actual = json.loads(command(['node','stress/suite.js']))
expected = json.loads((ROOT/'stress/results.json').read_text())
if actual != expected:
    raise SystemExit('Exploration results differ from the recorded run.')
command(['lake','build','Duper'])
command(['lake','build'], 'build-output.txt')
command(['lake','env','lean','Audit.lean'], 'audit-output.txt')
command(['lake','env','lean','Catalog.lean'], 'catalog-output.txt')
command(['lake','env','lean','tests/SemanticRegressions.lean'])
command(['lake','env','lean','tests/Automation.lean'])
command(['lake','env','lean','tests/PipelineRegressions.lean'])
command(['lake','env','lean','tests/AuctionRegressions.lean'])
command(['lake','build','auction-demo'])
command([sys.executable, 'tests/test_auction_demo.py'])
command([sys.executable, 'tests/test_pipeline_cli.py'])
print((ROOT/'audit-output.txt').read_text().splitlines()[-1])
print('All 20 topics, finite certificate regeneration, named references, semantic/pipeline/CLI regressions, automation, build and axiom audit passed.')
