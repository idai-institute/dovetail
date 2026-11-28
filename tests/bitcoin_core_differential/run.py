#!/usr/bin/env python3
"""Optional differential audit against pinned Bitcoin Core; no node is started.

Requires an unmodified Core source archive/checkout, CMake, and a C++20 compiler.
Run through scripts/resource_limited_run.py; see README.md in this directory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
COMMIT = 'd0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3'
SOURCE_DIGEST = 'fd359370275b5fd976c65321e638a3ac61a040590641f0676e862323bbd086ef'
SOURCES = [
    'script/interpreter.cpp', 'primitives/transaction.cpp', 'script/script.cpp',
    'pubkey.cpp', 'hash.cpp', 'uint256.cpp', 'util/strencodings.cpp',
    'crypto/sha256.cpp', 'crypto/sha1.cpp', 'crypto/ripemd160.cpp',
    'crypto/sha512.cpp', 'crypto/hmac_sha512.cpp', 'crypto/hex_base.cpp',
]


def source_digest(source):
    """Pin the entire src tree, including headers and bundled secp256k1."""
    digest = hashlib.sha256()
    for path in sorted(p for p in source.rglob('*') if p.is_file()):
        digest.update(path.relative_to(source).as_posix().encode() + b'\0')
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def run(command):
    subprocess.run(list(map(str, command)), cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('core_source', type=Path)
    parser.add_argument('build_directory', type=Path)
    parser.add_argument('--suite', choices=['all', 'script', 'taproot'], default='all')
    args = parser.parse_args()
    core = args.core_source.resolve()
    source = core/'src'
    build = args.build_directory.resolve()
    if build.is_relative_to(core):
        parser.error('Build directory must be outside the pinned Core source tree')
    if not source.is_dir() or source_digest(source) != SOURCE_DIGEST:
        parser.error(f'Core src tree differs from unmodified {COMMIT}')
    build.mkdir(parents=True, exist_ok=True)
    secp = source/'secp256k1'
    run(['cmake', '-S', secp, '-B', build/'secp', '-DBUILD_SHARED_LIBS=OFF',
         '-DSECP256K1_BUILD_BENCHMARK=OFF', '-DSECP256K1_BUILD_TESTS=OFF',
         '-DSECP256K1_BUILD_EXHAUSTIVE_TESTS=OFF', '-DSECP256K1_BUILD_CTIME_TESTS=OFF',
         '-DSECP256K1_BUILD_EXAMPLES=OFF', '-DCMAKE_BUILD_TYPE=Release'])
    run(['cmake', '--build', build/'secp', '-j1'])
    libraries = list((build/'secp').rglob('libsecp256k1.a'))
    if len(libraries) != 1:
        raise RuntimeError(f'Expected one static secp256k1 library: {libraries}')
    objects = []
    for path in [*(source/name for name in SOURCES), HERE/'oracle.cpp']:
        obj = build/(path.parent.name + '-' + path.name + '.o')
        objects.append(obj)
        # keep: Recompile every object: header/source changes must never reuse stale code.
        run(['c++', '-std=c++20', '-O1', '-ffunction-sections', '-fdata-sections',
             '-I', source, '-I', secp/'include', '-c', path, '-o', obj])
    oracle = build/'oracle'
    run(['c++', '-Wl,--gc-sections', *objects, libraries[0], '-o', oracle])
    run(['lake', 'build', 'bitcoin-wire-demo'])
    suites = ['script', 'taproot'] if args.suite == 'all' else [args.suite]
    reports = {}
    for suite in suites:
        report = build/(suite + '-results.json')
        run([sys.executable, HERE/('compare_' + suite + '.py'), core, oracle, report])
        reports[suite] = json.loads(report.read_text())
    (build/'results.json').write_text(json.dumps({
        'core_commit': COMMIT, 'core_src_sha256': SOURCE_DIGEST,
        'suites': reports,
    }, indent=2) + '\n')
    print(f'Passed all requested differential suites; results: {build/"results.json"}')


if __name__ == '__main__':
    main()
