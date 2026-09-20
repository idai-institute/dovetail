#!/usr/bin/env python3
"""Check an agent-authored verification bundle; never generate protocol or proof code."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r'^[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*$')
ALLOWED = '[`propext, `Classical.choice, `Quot.sound]'


def check_manifest(path):
    data = json.loads(path.read_text())
    if not isinstance(data, dict):
        raise ValueError('Manifest must be a JSON object')
    if data.get('schema') != 'dovetail-verification-v1':
        raise ValueError('Expected schema dovetail-verification-v1')
    for key in ('module', 'bundle', 'certificate'):
        if not isinstance(data.get(key), str) or not NAME.fullmatch(data[key]):
            raise ValueError(f'Invalid Lean name: {key}')
    source = ROOT.joinpath(*data['module'].split('.')).with_suffix('.lean')
    if not source.is_file():
        raise ValueError(f'Module source does not exist: {source}')
    if not isinstance(data.get('assumptions'), list) or not all(isinstance(x, str) for x in data['assumptions']):
        raise ValueError('assumptions must be an explicit list of model-assumption descriptions')
    return data


def audit_source(data):
    return f'''import {data['module']}
import Dovetail.Protocol.Verification

example : Dovetail.Verification.Certificate {data['bundle']} := {data['certificate']}
#print axioms {data['certificate']}
#reduce ({data['bundle']}.requirements.map Dovetail.Verification.Requirement.name)

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut state : Lean.CollectAxioms.State := {{}}
  for name in #[`{data['certificate']}, `{data['bundle']}] do
    let (_, nextState) := ((Lean.CollectAxioms.collect name).run env).run state
    state := nextState
    for ax in state.axioms do
      unless {ALLOWED}.contains ax do
        throwError "Unexpected axiom {{ax}} in {{name}}"
  logInfo "Dovetail certificate dependency audit passed."
'''


def run(args):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def input_digest():
    paths = sorted([*ROOT.glob('*.lean'), *ROOT.joinpath('Dovetail').rglob('*.lean'),
                    ROOT/'lean-toolchain', ROOT/'lake-manifest.json'])
    digest = hashlib.sha256()
    for path in paths:
        digest.update(str(path.relative_to(ROOT)).encode() + b'\0' + path.read_bytes() + b'\0')
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['check'])
    parser.add_argument('manifest', type=Path)
    parser.add_argument('--json', action='store_true', help='Emit a machine-readable verification report')
    args = parser.parse_args()
    try:
        data = check_manifest(args.manifest.resolve())
        source_digest = input_digest()
        build = run(['lake', 'build', data['module']])
        with tempfile.NamedTemporaryFile(mode='w', suffix='.lean', prefix='dovetail-check-', delete=False) as handle:
            handle.write(audit_source(data))
            source = Path(handle.name)
        try:
            evidence = run(['lake', 'env', 'lean', str(source)])
        finally:
            source.unlink(missing_ok=True)
        if input_digest() != source_digest:
            raise RuntimeError('Source or dependency lock changed during verification; run the check again.')
        report = {
            'source_sha256': source_digest,
            'lean_toolchain': (ROOT/'lean-toolchain').read_text().strip(),
            'status': 'verified',
            'module': data['module'],
            'bundle': data['bundle'],
            'certificate': data['certificate'],
            'model_assumptions': data['assumptions'],
            'assumption_scope': 'Descriptions supplied by the author; external implementation realization is not inferred.',
            'evidence': evidence,
            'build': build,
        }
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(f"Verified {data['certificate']}")
            print(evidence.rstrip())
            print('Declared model assumptions:')
            for assumption in data['assumptions']:
                print(f'  - {assumption}')
    except (OSError, ValueError, RuntimeError) as error:
        if args.json:
            print(json.dumps({'status': 'failed', 'error': str(error)}, indent=2))
        else:
            print(str(error), file=sys.stderr)
        return 1
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
