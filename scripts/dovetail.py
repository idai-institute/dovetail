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
# keep: Top-level directories of standalone audit witnesses and vendored review
# evidence, and the downstream `lean2exec` and `exchange` packages (they import
# Dovetail; Dovetail never imports them). They belong to no root Lake library, so editing
# them must not make every protocol report stale. `check_manifest` and
# `input_digest` fail closed if a checked module or fingerprinted source could
# depend on them.
EXCLUDED_SOURCE_DIRECTORIES = frozenset({'audits', 'experiments', 'lean2exec', 'exchange'})


def excluded_module(module):
    return module.split('.', 1)[0] in EXCLUDED_SOURCE_DIRECTORIES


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
    if excluded_module(data['module']):
        raise ValueError(f"Module {data['module']} is outside the report fingerprint; audit witnesses cannot be certified")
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
    allowed = set(args.allow_assumption)
    banned = set(args.ban_assumption)
    for name in args.allow_package:
        allowed.update(groups[name])
    for name in args.ban_package:
        banned.update(groups[name])
    selected = ([] if getattr(args, 'model_only', False) else
                list(dict.fromkeys(args.claim)) if args.claim else list(arguments))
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
    root = ROOT.resolve()

    def unreadable(error):
        raise error

    for directory, subdirectories, files in os.walk(ROOT, followlinks=True, onerror=unreadable):
        physical = Path(directory).resolve()
        if physical in seen:
            subdirectories.clear()
            continue
        seen.add(physical)
        excluded = {'.git', '.lake'} | (EXCLUDED_SOURCE_DIRECTORIES if physical == root else set())
        subdirectories[:] = sorted(name for name in subdirectories if name not in excluded)
        for name in sorted(files):
            if name.endswith('.lean'):
                yield Path(directory)/name


def excluded_imports(path):
    """Read the Lean import header, including module modifiers and quoted names.

    Imports are header commands, not lines: whitespace can include newlines
    and nested block comments. Stop at the first body command so examples in
    docstrings, strings and syntax quotations are not treated as imports.
    This guards source provenance; it is not a Lean parser or a code sandbox.
    """
    text = path.read_text()
    position = 0

    def token():
        nonlocal position
        while position < len(text):
            if text[position].isspace() or text[position] == '\ufeff':
                position += 1
            elif text.startswith('--', position):
                end = text.find('\n', position)
                position = len(text) if end < 0 else end + 1
            elif text.startswith('/-', position):
                depth = 1
                position += 2
                while position < len(text) and depth:
                    if text.startswith('/-', position):
                        depth += 1
                        position += 2
                    elif text.startswith('-/', position):
                        depth -= 1
                        position += 2
                    else:
                        position += 1
                if depth:
                    raise ValueError(f'{path}: unterminated import-header comment')
            else:
                break
        start = position
        while position < len(text):
            if text[position].isspace() or text.startswith(('--', '/-'), position):
                break
            if text[position] == '«':
                end = text.find('»', position + 1)
                if end < 0:
                    raise ValueError(f'{path}: unterminated quoted import name')
                position = end + 1
            else:
                position += 1
        return text[start:position]

    found = []
    current = token()
    if current == 'module':
        current = token()
    if current == 'prelude':
        current = token()
    while True:
        # keep: Lean 4.34 module headers allow `public meta import` and `import all`.
        # A public/meta body command still ends the import header.
        if current == 'public':
            current = token()
        if current == 'meta':
            current = token()
        if current != 'import':
            break
        module = token()
        if module in ('runtime', 'all'):
            module = token()
        if not module:
            raise ValueError(f'{path}: missing module in import header')
        root = module[1:module.index('»')] if module.startswith('«') else module.split('.', 1)[0]
        if root in EXCLUDED_SOURCE_DIRECTORIES:
            found.append(module)
        current = token()
    return found


def input_digest():
    sources = list(lean_sources())
    for source in sources:
        if excluded := excluded_imports(source):
            raise ValueError(f'{source.relative_to(ROOT)} imports {", ".join(excluded)}, '
                             'which is outside the report fingerprint')
    paths = {*sources,
                    *ROOT.joinpath('protocols').rglob('*.json'), ROOT/'scripts/dovetail.py',
                    ROOT/'scripts/kernel_replay.py', ROOT/'scripts/lean_run.py', ROOT/'scripts/specification.py',
                    ROOT/'lean-toolchain', ROOT/'lake-manifest.json'}
    for lakefile in ('lakefile.toml', 'lakefile.lean'):
        if (ROOT/lakefile).is_file():
            paths.add(ROOT/lakefile)
    digest = hashlib.sha256()
    for path in sorted(paths):
        digest.update(str(path.relative_to(ROOT)).encode() + b'\0' + path.read_bytes() + b'\0')
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['check', 'check-request', 'inspect'])
    parser.add_argument('manifest', type=Path)
    parser.add_argument('--json', action='store_true', help='Emit a machine-readable verification report')
    for flag in ('allow-assumption', 'allow-package', 'ban-assumption', 'ban-package', 'claim'):
        parser.add_argument('--' + flag, action='append', default=[])
    parser.add_argument('--strict-assumptions', action='store_true', help='Require a typed v3 assumption audit')
    parser.add_argument('--model-only', action='store_true', help='Check the model certificate without selecting external conditional claims')
    parser.add_argument('--specification', type=Path, help='Requester-owned sealed specification JSON')
    parser.add_argument('--specification-sha256', help='Digest supplied by the requester, independently of the candidate')
    parser.add_argument('--ban-logical-axiom', action='append', default=[],
                        choices=['propext', 'Classical.choice', 'Quot.sound'])
    args = parser.parse_args()
    try:
        if args.model_only and args.claim:
            raise ValueError('--model-only and --claim are mutually exclusive')
        if bool(args.specification) != bool(args.specification_sha256):
            raise ValueError('A trusted specification requires both --specification and --specification-sha256')
        if args.command == 'check-request' and not args.specification:
            raise ValueError('check-request requires a requester-owned specification and its independently supplied digest')
        request = None
        if args.specification:
            from specification import load_request, verify_request, checked_local_modules
            request = load_request(args.specification, args.specification_sha256)
            verify_request(request, compiled=False)
        manifest_path = args.manifest.resolve()
        manifest_sha256 = hashlib.sha256(manifest_path.read_bytes()).hexdigest()
        data = check_manifest(manifest_path)
        if request and not data['module'].startswith('Dovetail.'):
            raise ValueError('Request candidates must be under the kernel-replayed Dovetail library')
        source_digest = input_digest()
        build = run(['lake', 'build', 'dovetail-audit', data['module']])
        if request:
            verify_request(request)
        schema = {'dovetail-verification-v1': 'v1', 'dovetail-verification-v2': 'v2',
                  'dovetail-verification-v3': 'v3'}[data['schema']]
        backend_args = ['lake', 'env', './.lake/build/bin/dovetail-audit', schema,
                        data['module'], data['bundle'], data['certificate'],
                        data.get('assurance', '-'), data.get('assumption_audit', '-')]
        if request:
            backend_args += ['--specification', request['module'], request['declaration']]
        backend_args += args.ban_logical_axiom
        backend = json.loads(run(backend_args))
        if request:
            checked_local_modules(backend)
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
        if args.command in ('check', 'check-request'):
            replay_roots = [data['bundle'], data['certificate']]
            if data.get('assurance'):
                replay_roots.append(data['assurance'])
            if data.get('assumption_audit'):
                replay_roots.append(data['assumption_audit'])
            if request:
                replay_roots.append(request['declaration'])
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
        if request:
            load_request(args.specification, args.specification_sha256)
            verify_request(request)
        report = {
            'source_sha256': source_digest,
            'manifest_sha256': manifest_sha256,
            'lean_toolchain': (ROOT/'lean-toolchain').read_text().strip(),
            'status': 'verified' if replay is not None else 'inspected',
            'module': data['module'],
            'bundle': data['bundle'],
            'certificate': data['certificate'],
            'specification_status': 'matched' if request else 'self-declared',
            'request_satisfied': request is not None and replay is not None,
            'specification_sha256': args.specification_sha256,
            'specification': None if request is None else request['declaration'],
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
            print('Specification: ' + ('matched requester-owned request' if request else
                                       'self-declared requirements; no external request checked'))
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
