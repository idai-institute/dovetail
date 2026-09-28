#!/usr/bin/env python3
"""Check an agent-authored verification bundle; never generate protocol or proof code."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r'^[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*$')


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


def lean_sources():
    """Include custom local libraries, following directory aliases without cycles.

    Lake dependencies and build products are represented by the lockfile, not
    by mutable contents of .lake. The digest is source provenance, not an OS
    sandbox or an attestation of the compiler and installed dependency binaries.
    """
    seen = set()

    def unreadable(error):
        raise error

    for directory, subdirectories, files in os.walk(ROOT, followlinks=True, onerror=unreadable):
        physical = Path(directory).resolve()
        if physical in seen:
            subdirectories.clear()
            continue
        seen.add(physical)
        subdirectories[:] = sorted(name for name in subdirectories if name not in {'.git', '.lake'})
        for name in sorted(files):
            if name.endswith('.lean'):
                yield Path(directory)/name


def input_digest():
    paths = {*lean_sources(),
                    *ROOT.joinpath('protocols').rglob('*.json'), ROOT/'scripts/dovetail.py',
                    ROOT/'scripts/kernel_replay.py',
                    ROOT/'lean-toolchain', ROOT/'lake-manifest.json'}
    if (ROOT/'lakefile.toml').is_file():
        paths.add(ROOT/'lakefile.toml')
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(str(path.relative_to(ROOT)).encode() + b'\0' + path.read_bytes() + b'\0')
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['check', 'inspect'])
    parser.add_argument('manifest', type=Path)
    parser.add_argument('--json', action='store_true', help='Emit a machine-readable verification report')
    for flag in ('allow-assumption', 'allow-package', 'ban-assumption', 'ban-package', 'claim'):
        parser.add_argument('--' + flag, action='append', default=[])
    parser.add_argument('--strict-assumptions', action='store_true', help='Require a typed v3 assumption audit')
    parser.add_argument('--ban-logical-axiom', action='append', default=[],
                        choices=['propext', 'Classical.choice', 'Quot.sound'])
    args = parser.parse_args()
    try:
        manifest_path = args.manifest.resolve()
        manifest_sha256 = hashlib.sha256(manifest_path.read_bytes()).hexdigest()
        data = check_manifest(manifest_path)
        source_digest = input_digest()
        build = run(['lake', 'build', 'dovetail-audit', data['module']])
        schema = {'dovetail-verification-v1': 'v1', 'dovetail-verification-v2': 'v2',
                  'dovetail-verification-v3': 'v3'}[data['schema']]
        backend_args = ['lake', 'env', './.lake/build/bin/dovetail-audit', schema,
                        data['module'], data['bundle'], data['certificate'],
                        data.get('assurance', '-'), data.get('assumption_audit', '-'),
                        *args.ban_logical_axiom]
        backend = json.loads(run(backend_args))
        requirements = backend['requirements']
        if (not isinstance(requirements, list) or not requirements
                or not all(isinstance(name, str) for name in requirements)
                or len(set(requirements)) != len(requirements)):
            raise RuntimeError('Lean produced an invalid requirement-name report.')
        axioms = backend['axioms']
        assurance = None
        if data['schema'] in ('dovetail-verification-v2', 'dovetail-verification-v3'):
            external, established, arguments, dependencies = backend['assurance']
            assurance = {
                'external_contracts': [dict(name=name, description=description, status='external-obligation')
                                       for name, description in external],
                'established_contracts': [dict(name=name, description=description, status='proved')
                                          for name, description in established],
                'conditional_arguments': [dict(name=name, description=description, dependencies=requires)
                                          for name, description, requires in arguments],
                'certificate_dependencies': dependencies,
            }
        packages = None
        if data['schema'] == 'dovetail-verification-v3':
            packages = backend['packages']
        policy = check_assumption_policy(assurance, packages, args)
        replay = None
        if args.command == 'check':
            replay_roots = [data['bundle'], data['certificate']]
            if data.get('assurance'):
                replay_roots.append(data['assurance'])
            if data.get('assumption_audit'):
                replay_roots.append(data['assumption_audit'])
            replay = json.loads(run(['lake', 'env', './.lake/build/bin/dovetail-audit',
                                     '--replay', data['module'], *replay_roots]))
            if replay.get('status') != 'verified':
                raise RuntimeError('Kernel replay did not produce a verified report.')
        if replay is None:
            evidence = (f"Declared dependency scan for '{data['certificate']}' reported axioms: "
                        f"[{', '.join(axioms)}]\n{json.dumps(requirements)}\n"
                        'Metadata, type and assumption-policy inspection passed; proof bodies were not replayed.\n')
        else:
            evidence = (f"'{data['certificate']}' depends on axioms: [{', '.join(axioms)}]\n" +
                        json.dumps(requirements) + '\nDovetail certificate dependency and kernel-replay audit passed.\n')
        if input_digest() != source_digest:
            raise RuntimeError('Source or dependency lock changed during verification; run the check again.')
        if hashlib.sha256(manifest_path.read_bytes()).hexdigest() != manifest_sha256:
            raise RuntimeError('Manifest changed during verification; run the check again.')
        report = {
            'source_sha256': source_digest,
            'manifest_sha256': manifest_sha256,
            'lean_toolchain': (ROOT/'lean-toolchain').read_text().strip(),
            'status': 'verified' if replay is not None else 'inspected',
            'module': data['module'],
            'bundle': data['bundle'],
            'certificate': data['certificate'],
            'requirements': requirements,
            'requirement_count': len(requirements),
            'kernel_checked_declarations': None if replay is None else replay['kernel_checked_declarations'],
            'proof_body_status': 'kernel-replayed' if replay is not None else 'not-replayed',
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
            verb = 'Verified' if replay is not None else 'Inspected'
            print(f"{verb} {data['certificate']}")
            print(evidence.rstrip())
            if replay is None:
                print('Proof bodies were not replayed; this is not a verification result.')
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
