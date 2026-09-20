#!/usr/bin/env python3
"""Check an agent-authored verification bundle; never generate protocol or proof code."""
import argparse
import ast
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
    if data.get('schema') not in ('dovetail-verification-v1', 'dovetail-verification-v2'):
        raise ValueError('Expected schema dovetail-verification-v1 or dovetail-verification-v2')
    for key in ('module', 'bundle', 'certificate'):
        if not isinstance(data.get(key), str) or not NAME.fullmatch(data[key]):
            raise ValueError(f'Invalid Lean name: {key}')
    if data['schema'] == 'dovetail-verification-v2':
        if not isinstance(data.get('assurance'), str) or not NAME.fullmatch(data['assurance']):
            raise ValueError('Invalid Lean name: assurance')
    elif 'assurance' in data:
        raise ValueError('Structured assurance requires schema dovetail-verification-v2')
    source = ROOT.joinpath(*data['module'].split('.')).with_suffix('.lean')
    if not source.is_file():
        raise ValueError(f'Module source does not exist: {source}')
    if not isinstance(data.get('assumptions'), list) or not all(isinstance(x, str) for x in data['assumptions']):
        raise ValueError('assumptions must be an explicit list of model-assumption descriptions')
    return data


def audit_source(data):
    names = [data['certificate'], data['bundle']]
    assurance_check = ''
    if data['schema'] == 'dovetail-verification-v2':
        names.append(data['assurance'])
        assurance_check = f'''noncomputable example : Dovetail.Verification.Assurance {data['bundle']} := {data['assurance']}
#eval IO.println "DOVETAIL_ASSURANCE_BEGIN"
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
#reduce {data['assurance']}.summary
#eval IO.println "DOVETAIL_ASSURANCE_END"
'''
    roots = ', '.join('`' + name for name in names)
    return f'''import {data['module']}
import Dovetail.Protocol.Assurance

example : Dovetail.Verification.Certificate {data['bundle']} := {data['certificate']}
#print axioms {data['certificate']}
#eval IO.println "DOVETAIL_REQUIREMENTS_BEGIN"
set_option maxRecDepth 32768 in
#reduce ({data['bundle']}.requirements.map Dovetail.Verification.Requirement.name)
#eval IO.println "DOVETAIL_REQUIREMENTS_END"
{assurance_check}
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut state : Lean.CollectAxioms.State := {{}}
  for name in #[{roots}] do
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
        start, end = 'DOVETAIL_REQUIREMENTS_BEGIN\n', '\nDOVETAIL_REQUIREMENTS_END'
        if evidence.count(start) != 1 or evidence.count(end) != 1:
            raise RuntimeError('Lean did not produce exactly one requirement report.')
        before, rest = evidence.split(start, 1)
        payload, after = rest.split(end, 1)
        requirements = ast.literal_eval(payload.strip())
        if (not isinstance(requirements, list) or not requirements
                or not all(isinstance(name, str) for name in requirements)
                or len(set(requirements)) != len(requirements)):
            raise RuntimeError('Lean produced an invalid requirement-name report.')
        evidence = before + payload + after
        assurance = None
        if data['schema'] == 'dovetail-verification-v2':
            start, end = 'DOVETAIL_ASSURANCE_BEGIN\n', '\nDOVETAIL_ASSURANCE_END'
            if evidence.count(start) != 1 or evidence.count(end) != 1:
                raise RuntimeError('Lean did not produce exactly one structured assurance report.')
            before, rest = evidence.split(start, 1)
            payload, after = rest.split(end, 1)
            external, established, arguments, dependencies = ast.literal_eval(payload.strip())
            assurance = {
                'external_contracts': [dict(name=name, description=description, status='external-obligation')
                                       for name, description in external],
                'established_contracts': [dict(name=name, description=description, status='proved')
                                          for name, description in established],
                'conditional_arguments': [dict(name=name, description=description, dependencies=requires)
                                          for name, description, requires in arguments],
                'certificate_dependencies': dependencies,
            }
            evidence = before + after
        if input_digest() != source_digest:
            raise RuntimeError('Source or dependency lock changed during verification; run the check again.')
        report = {
            'source_sha256': source_digest,
            'lean_toolchain': (ROOT/'lean-toolchain').read_text().strip(),
            'status': 'verified',
            'module': data['module'],
            'bundle': data['bundle'],
            'certificate': data['certificate'],
            'requirements': requirements,
            'requirement_count': len(requirements),
            'model_assumptions': data['assumptions'],
            'assumption_scope': 'Descriptions supplied by the author; external implementation realization is not inferred.',
            'evidence': evidence,
            'build': build,
            'assurance': assurance,
            'deployment_status': 'external-obligations-remain' if assurance and assurance['external_contracts'] else 'not-assessed',
        }
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(f"Verified {data['certificate']}")
            print(evidence.rstrip())
            if assurance:
                print('Checked contract report:')
                for contract in assurance['established_contracts'] + assurance['external_contracts']:
                    print(f"  [{contract['status']}] {contract['name']}: {contract['description']}")
                for argument in assurance['conditional_arguments']:
                    print(f"  {argument['name']} requires: {', '.join(argument['dependencies']) or '(none)'}")
            print('Declared model assumptions:')
            for assumption in data['assumptions']:
                print(f'  - {assumption}')
    except (OSError, ValueError, RuntimeError, SyntaxError, TypeError) as error:
        if args.json:
            print(json.dumps({'status': 'failed', 'error': str(error)}, indent=2))
        else:
            print(str(error), file=sys.stderr)
        return 1
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
