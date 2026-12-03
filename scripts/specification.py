#!/usr/bin/env python3
"""Seal a reviewed Lean request before synthesis. Run under resource_limited_run.py."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r'^[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*$')
FOUNDATIONS = ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def command(args):
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    return result.stdout


def local_modules(module, declaration):
    metadata = json.loads(command(['lake', 'env', './.lake/build/bin/dovetail-audit',
                                   '--specification', module, declaration]))
    return checked_local_modules(metadata)


def checked_local_modules(metadata):
    """Only pinned dependencies may bypass Dovetail's proof-body replay.

    Classify actual compiled paths, including orphan .oleans without source;
    namespace spelling or the mere absence of a local .lean file is not trust.
    """
    local = []
    build_root = (ROOT/'.lake/build/lib/lean').resolve()
    for name, location in metadata['module_files']:
        location = Path(location)
        location = (location if location.is_absolute() else ROOT/location).resolve()
        if name == 'Dovetail' or name.startswith('Dovetail.'):
            if location != compiled_path(name).resolve() or not source_path(name).is_file():
                raise ValueError('Unpinned Dovetail module location: ' + name)
            local.append(name)
        elif location.is_relative_to(build_root):
            raise ValueError('Request verification rejects local modules outside kernel replay: ' + name)
    return sorted(local)


def source_path(module):
    return ROOT.joinpath(*module.split('.')).with_suffix('.lean')


def compiled_path(module):
    return ROOT.joinpath('.lake/build/lib/lean', *module.split('.')).with_suffix('.olean')


def load_request(path, expected_digest):
    raw = path.read_bytes()
    if not re.fullmatch('[a-f0-9]{64}', expected_digest) or hashlib.sha256(raw).hexdigest() != expected_digest:
        raise ValueError('Trusted specification digest mismatch')
    data = json.loads(raw)
    if not isinstance(data, dict) or data.get('schema') != 'dovetail-specification-v1':
        raise ValueError('Invalid sealed specification schema')
    for key in ('module', 'declaration'):
        if not isinstance(data.get(key), str) or not NAME.fullmatch(data[key]):
            raise ValueError('Invalid specification ' + key)
    if not data['module'].startswith('Dovetail.'):
        raise ValueError('Specification modules must be under the kernel-replayed Dovetail library')
    modules = data.get('modules')
    if not isinstance(modules, dict) or data['module'] not in modules:
        raise ValueError('Specification closure omits its module')
    for module, hashes in modules.items():
        if not NAME.fullmatch(module) or not isinstance(hashes, dict):
            raise ValueError('Invalid specification dependency')
        for kind in ('source', 'compiled'):
            if not isinstance(hashes.get(kind), str) or not re.fullmatch('[a-f0-9]{64}', hashes[kind]):
                raise ValueError('Invalid specification dependency digest')
    if not isinstance(data.get('foundations'), dict) or set(data['foundations']) != set(FOUNDATIONS):
        raise ValueError('Specification foundation pins are incomplete')
    return data


def verify_request(data, compiled=True):
    for name, expected in data['foundations'].items():
        if digest(ROOT/name) != expected:
            raise ValueError('Trusted specification foundation changed: ' + name)
    for module, hashes in data['modules'].items():
        if digest(source_path(module)) != hashes['source']:
            raise ValueError('Trusted specification source changed: ' + module)
        if compiled and digest(compiled_path(module)) != hashes['compiled']:
            raise ValueError('Trusted specification compiled dependency changed: ' + module)
    if compiled and local_modules(data['module'], data['declaration']) != sorted(data['modules']):
        raise ValueError('Trusted specification dependency closure changed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('module')
    parser.add_argument('declaration')
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if not NAME.fullmatch(args.module) or not args.module.startswith('Dovetail.') or not NAME.fullmatch(args.declaration):
        parser.error('Expected a Dovetail module and a Lean declaration name')
    command(['lake', 'build', 'dovetail-audit', args.module])
    modules = local_modules(args.module, args.declaration)
    data = {'schema': 'dovetail-specification-v1', 'module': args.module,
            'declaration': args.declaration,
            'modules': {m: {'source': digest(source_path(m)), 'compiled': digest(compiled_path(m))}
                        for m in modules},
            'foundations': {name: digest(ROOT/name) for name in FOUNDATIONS}}
    replay = json.loads(command(['lake', 'env', './.lake/build/bin/dovetail-audit',
                                 '--replay', args.module, args.declaration]))
    if replay.get('status') != 'verified':
        raise ValueError('Specification failed kernel replay')
    verify_request(data)
    # keep: Do not overwrite the request accepted by a caller in an earlier run.
    with args.output.open('x') as handle:
        handle.write(json.dumps(data, indent=2) + '\n')
    print(json.dumps({'specification': str(args.output), 'sha256': digest(args.output),
                      'local_modules': len(modules)}))


if __name__ == '__main__':
    main()
