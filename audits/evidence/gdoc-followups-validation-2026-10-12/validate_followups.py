#!/usr/bin/env python3
"""Reproduce the follow-up checks under scripts/resource_limited_run.py.

Rebuild the whole library and replay each certificate's dependency closure.
This is distinct from the preserved baseline's every-module kernel replay.
"""
import ast
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent

def command(args, log):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (OUT/log).write_text(result.stdout)
    if result.returncode:
        print(result.stdout, flush=True)
        raise SystemExit(result.returncode)
    print('Passed: ' + ' '.join(args), flush=True)
    return result.stdout

imports = set((ROOT/'Dovetail.lean').read_text().splitlines())
modules = {'import ' + str(p.relative_to(ROOT).with_suffix('')).replace('/', '.')
           for p in (ROOT/'Dovetail').rglob('*.lean')}
assert modules <= imports, sorted(modules-imports)
command(['lake', 'build'], 'final-build.log')
command(['lake', 'env', 'lean', '-t0', '-j1', 'Audit.lean'], 'axioms.txt')
command(['lake', 'env', 'lean', '-t0', '-j1', 'Catalog.lean'], 'catalog.txt')
# Use the repository's normal Lean regression and executable-documentation list.
regressions = []
for node in ast.walk(ast.parse((ROOT/'scripts/validate.py').read_text())):
    if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Name) or node.func.id != 'command' or not node.args:
        continue
    try:
        args = ast.literal_eval(node.args[0])
    except (ValueError, TypeError):
        continue
    if args[:3] == ['lake', 'env', 'lean'] and any(str(x).startswith(('tests/', 'docs/examples/')) for x in args):
        regressions.append(args)
for args in regressions:
    command(args[:3] + ['-t0', '-j1'] + args[3:], Path(args[-1]).stem + '.log')
command(['lake', 'build', 'dovetail-audit', 'auction-demo', 'use-cases-demo'], 'executables.log')
for test in ['test_source_fingerprint', 'test_auction_demo', 'test_use_cases_demo', 'test_pipeline_cli', 'test_specification', 'test_audit_extension_request']:
    command([sys.executable, 'tests/' + test + '.py'], test + '.log')

spec = importlib.util.spec_from_file_location('dovetail_cli', ROOT/'scripts/dovetail.py')
cli = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cli)
digest = cli.input_digest()
reports = []
for manifest in sorted((ROOT/'protocols').rglob('*.json')):
    relative = str(manifest.relative_to(ROOT))
    report = json.loads(command([sys.executable, 'scripts/dovetail.py', 'check', relative,
                                 '--model-only', '--json'], relative.replace('/', '__')))
    assert report['status'] == 'verified', report
    assert report['proof_body_status'] == 'kernel-replayed', report
    assert report['source_sha256'] == digest, relative
    reports.append({'manifest': relative, **report})
assert cli.input_digest() == digest, 'Source changed during certificate replay'
(ROOT/'protocol-output.json').write_text(json.dumps(reports, indent=2) + '\n')
(OUT/'protocol-output.json').write_text(json.dumps(reports, indent=2) + '\n')
command([sys.executable, 'scripts/documentation.py'], 'documentation.log')
command([sys.executable, 'scripts/documentation.py', '--check'], 'documentation-check.log')
summary = {
    'status': 'passed', 'completed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_sha256': digest, 'production_modules': len(modules),
    'lean_regression_and_documentation_commands': len(regressions),
    'python_integration_suites': 6,
    'manifests': len(reports), 'requirements': sum(r['requirement_count'] for r in reports),
    'axiom_audit': (OUT/'axioms.txt').read_text().splitlines()[-1],
    'kernel_replay_scope': 'Every certificate and its Dovetail proof-dependency closure; the baseline every-module replay is recorded separately.',
    'original_formalization_sha256': hashlib.sha256((ROOT/'docs/ORIGINAL_FORMALIZATION.md').read_bytes()).hexdigest(),
    'resource_limits': '2048 MiB process tree, no swap, CPU 200%, LEAN_NUM_THREADS=1; sequential invocation',
}
assert summary['original_formalization_sha256'] == '69a98a8dae16e007a2b5bd6c732048c3deb08c8fcdc69a34a59d964e1d918306'
(OUT/'validation.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps(summary), flush=True)
