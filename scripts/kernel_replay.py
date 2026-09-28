#!/usr/bin/env python3
"""Kernel-replay every production Dovetail module in its own bounded process."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    modules = []
    for line in (ROOT/'Dovetail.lean').read_text().splitlines():
        if line.startswith('import Dovetail.'):
            modules.append(line.removeprefix('import ').strip())
    if len(modules) != len(set(modules)):
        raise SystemExit('Dovetail.lean contains duplicate module imports')
    reports = []
    all_roots = set()
    declaration_entries = 0
    for index, module in enumerate(modules):
        command = [sys.executable, 'scripts/resource_limited_run.py', '--',
                   'lake', 'env', './.lake/build/bin/dovetail-audit',
                   '--module', module]
        result = subprocess.run(command, cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stderr + result.stdout)
        report = json.loads(result.stdout)
        if report.get('status') != 'verified' or report.get('module') != module:
            raise SystemExit(f'Invalid kernel-replay report for {module}: {report}')
        roots = report.get('roots')
        if not isinstance(roots, list) or report.get('module_roots') != len(roots):
            raise SystemExit(f'Invalid root list for {module}: {report}')
        reports.append(report)
        all_roots.update(roots)
        declaration_entries += len(roots)
        print(f"Passed kernel replay {index + 1}/{len(modules)}: {module}: "
              f"{len(roots)} roots, "
              f"{report['kernel_checked_declarations']} dependency declarations",
              flush=True)
    print(json.dumps({'status': 'verified', 'modules': len(modules),
        'declaration_entries': declaration_entries,
        'unique_declaration_names': len(all_roots),
        'duplicate_declaration_entries': declaration_entries - len(all_roots),
        'dependency_checks_with_overlap': sum(
            report['kernel_checked_declarations'] for report in reports)}, sort_keys=True))


if __name__ == '__main__':
    main()
