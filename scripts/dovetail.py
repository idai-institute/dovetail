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
    if data.get('schema') not in ('dovetail-verification-v1', 'dovetail-verification-v2', 'dovetail-verification-v3'):
        raise ValueError('Expected schema dovetail-verification-v1, v2 or v3')
    for key in ('module', 'bundle', 'certificate'):
        if not isinstance(data.get(key), str) or not NAME.fullmatch(data[key]):
            raise ValueError(f'Invalid Lean name: {key}')
    if data['schema'] in ('dovetail-verification-v2', 'dovetail-verification-v3'):
        if not isinstance(data.get('assurance'), str) or not NAME.fullmatch(data['assurance']):
            raise ValueError('Invalid Lean name: assurance')
    elif 'assurance' in data:
        raise ValueError('Structured assurance requires schema dovetail-verification-v2')
    if data['schema'] == 'dovetail-verification-v3':
        if not isinstance(data.get('assumption_audit'), str) or not NAME.fullmatch(data['assumption_audit']):
            raise ValueError('Invalid Lean name: assumption_audit')
    elif 'assumption_audit' in data:
        raise ValueError('Assumption packages require schema dovetail-verification-v3')
    source = ROOT.joinpath(*data['module'].split('.')).with_suffix('.lean')
    if not source.is_file():
        raise ValueError(f'Module source does not exist: {source}')
    if not isinstance(data.get('assumptions'), list) or not all(isinstance(x, str) for x in data['assumptions']):
        raise ValueError('assumptions must be an explicit list of model-assumption descriptions')
    return data


def audit_source(data, banned_axioms=()):
    names = [data['certificate'], data['bundle']]
    assurance_check = ''
    if data['schema'] in ('dovetail-verification-v2', 'dovetail-verification-v3'):
        names.append(data['assurance'])
        assurance_check = f'''noncomputable example : Dovetail.Verification.Assurance {data['bundle']} := {data['assurance']}
#eval IO.println "DOVETAIL_ASSURANCE_BEGIN"
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
#reduce {data['assurance']}.summary
#eval IO.println "DOVETAIL_ASSURANCE_END"
'''
    if data['schema'] == 'dovetail-verification-v3':
        names.append(data['assumption_audit'])
        assurance_check += f'''noncomputable example : Dovetail.Verification.AssumptionAudit {data['bundle']} := {data['assumption_audit']}
example : {data['assumption_audit']}.assurance = {data['assurance']} := rfl
#eval IO.println "DOVETAIL_PACKAGES_BEGIN"
set_option maxRecDepth 32768 in
#reduce {data['assumption_audit']}.summary
#eval IO.println "DOVETAIL_PACKAGES_END"
'''
    roots = ', '.join('`' + name for name in names)
    banned = '#[' + ', '.join('`' + name for name in banned_axioms) + ']'
    return f'''import {data['module']}
import Dovetail.Protocol.Assurance
import Dovetail.Protocol.Assumptions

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
      if ({banned} : Array Name).contains ax then
        throwError "Banned logical axiom {{ax}} in {{name}}"
  logInfo "Dovetail certificate dependency audit passed."
'''


def check_assumption_policy(assurance, packages, args):
    """Fail closed for unknown names and for unaudited legacy manifests."""
    requested = any((args.allow_assumption, args.allow_package, args.ban_assumption,
                     args.ban_package, args.claim, args.strict_assumptions))
    if packages is None:
        if requested:
            raise ValueError('Assumption policy requires a v3 typed assumption audit')
        return {'status': 'not-audited', 'scope': 'No package policy was checked.'}
    atoms = {p['name'] for p in assurance['external_contracts']}
    groups = {name: set(members) for name, _, members in packages}
    arguments = {p['name']: p['dependencies'] for p in assurance['conditional_arguments']}
    for names, known, kind in [(args.allow_assumption + args.ban_assumption, atoms, 'assumption'),
                              (args.allow_package + args.ban_package, groups, 'package'),
                              (args.claim, arguments, 'claim')]:
        unknown = set(names) - set(known)
        if unknown:
            raise ValueError(f'Unknown {kind}: {", ".join(sorted(unknown))}')
    explicit_allow = bool(args.allow_assumption or args.allow_package)
    allowed = set(args.allow_assumption) if explicit_allow else set(atoms)
    banned = set(args.ban_assumption)
    for name in args.allow_package:
        allowed.update(groups[name])
    for name in args.ban_package:
        banned.update(groups[name])
    selected = list(dict.fromkeys(args.claim)) if args.claim else list(arguments)
    dependencies = {'model-certificate': assurance['certificate_dependencies']}
    dependencies.update(('claim:' + name, arguments[name]) for name in selected)
    failures = {name: sorted(set(used) - allowed | set(used) & banned)
                for name, used in dependencies.items()
                if set(used) - allowed or set(used) & banned}
    if failures:
        raise ValueError('Assumption policy rejected dependent claims: ' + json.dumps(failures, sort_keys=True))
    required = set().union(*(set(used) for used in dependencies.values()))
    return {'status': 'accepted', 'allowed': sorted(allowed), 'banned': sorted(banned),
            'selected_claims': selected, 'required': sorted(required), 'dependencies': dependencies,
            'scope': 'Declared conditional premises only; permission does not establish truth, minimal dependencies, or completeness of the model.'}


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
    for flag in ('allow-assumption', 'allow-package', 'ban-assumption', 'ban-package', 'claim'):
        parser.add_argument('--' + flag, action='append', default=[])
    parser.add_argument('--strict-assumptions', action='store_true', help='Require a typed v3 assumption audit')
    parser.add_argument('--ban-logical-axiom', action='append', default=[],
                        choices=['propext', 'Classical.choice', 'Quot.sound'])
    args = parser.parse_args()
    try:
        data = check_manifest(args.manifest.resolve())
        source_digest = input_digest()
        build = run(['lake', 'build', data['module']])
        with tempfile.NamedTemporaryFile(mode='w', suffix='.lean', prefix='dovetail-check-', delete=False) as handle:
            handle.write(audit_source(data, args.ban_logical_axiom))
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
        if data['schema'] in ('dovetail-verification-v2', 'dovetail-verification-v3'):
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
        packages = None
        if data['schema'] == 'dovetail-verification-v3':
            start, end = 'DOVETAIL_PACKAGES_BEGIN\n', '\nDOVETAIL_PACKAGES_END'
            if evidence.count(start) != 1 or evidence.count(end) != 1:
                raise RuntimeError('Lean did not produce exactly one assumption package report.')
            before, rest = evidence.split(start, 1)
            payload, after = rest.split(end, 1)
            packages = ast.literal_eval(payload.strip())
            evidence = before + after
        policy = check_assumption_policy(assurance, packages, args)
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
            'assumption_packages': None if packages is None else [
                dict(name=name, description=description, members=members) for name, description, members in packages],
            'assumption_policy': policy,
            'banned_logical_axioms': args.ban_logical_axiom,
            'deployment_status': 'external-obligations-remain' if assurance and assurance['external_contracts'] else 'not-assessed',
        }
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(f"Verified {data['certificate']}")
            print(evidence.rstrip())
            print('Assumption policy: ' + policy['status'])
            if packages is not None:
                for name, description, members in packages:
                    print(f'  Package {name}: {", ".join(members)} — {description}')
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
