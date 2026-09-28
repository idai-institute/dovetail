#!/usr/bin/env python3
"""Regenerate DER edge fixtures using the pinned Core parser and libsecp256k1.

Run under scripts/resource_limited_run.py. Requires CMake, a C/C++ compiler, and
a checkout/archive of Core d0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3.
No Dovetail implementation supplies the expected results.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

COMMIT = 'd0f6d9953a15d7c7111d46dcb76ab2bb18e5dee3'
SOURCES = {
    'src/pubkey.cpp': 'a1d03ed5f2daeae947c6afd23e6e9a2fe3b3ff33c38273c78fb2d3da32a2cbfa',
    'src/script/interpreter.cpp': '84be207ff57e0124624aaa267fadb0d0c9dda163f899ceb86f43c84fd6532ff1',
}
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141


def function(source, name):
    start = source.index(name)
    return source[start:source.index('\n}', start) + 2]


def integer(value):
    raw = value.to_bytes(max(1, (value.bit_length() + 7) // 8), 'big')
    if raw[0] & 128:
        raw = b'\0' + raw
    return b'\x02' + bytes([len(raw)]) + raw


def cases():
    scalars = [0, 1, ORDER // 2, ORDER // 2 + 1, ORDER - 1, ORDER,
               ORDER + 1, 2**256 - 1, 2**256]
    for ri, r in enumerate(scalars):
        for si, s in enumerate(scalars):
            body = integer(r) + integer(s)
            yield f'scalar-{ri}-{si}', b'\x30' + bytes([len(body)]) + body
    for name, raw in [
        ('trailing-garbage', '3006020101020101ffff'),
        ('sequence-length-ignored', '3000020101020101'),
        ('negative-integer', '3006020180020101'),
        ('padded-integer', '300702020001020101'),
        ('long-length', '300702810101020101'),
        ('indefinite-integer-length', '30050280020101'),
        ('missing-integer-byte', '3006020101020201'),
        ('wrong-tag', '3106020101020101'),
    ]:
        yield name, bytes.fromhex(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('core_source', type=Path)
    parser.add_argument('build_directory', type=Path)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('der-edges.json'))
    args = parser.parse_args()
    core = args.core_source.resolve()
    build = args.build_directory.resolve()
    build.mkdir(parents=True, exist_ok=True)
    for path, expected in SOURCES.items():
        if hashlib.sha256((core/path).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f'{path} differs from pinned Core {COMMIT}')
    pubkey = (core/'src/pubkey.cpp').read_text()
    interpreter = (core/'src/script/interpreter.cpp').read_text()
    lax = function(pubkey, 'int ecdsa_signature_parse_der_lax(')
    strict = function(interpreter, 'bool static IsValidSignatureEncoding(')
    program = '''#include <secp256k1.h>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
#include <iomanip>
''' + lax + '\n' + strict + '''
int main() {
    std::string hex;
    while (std::cin >> hex) {
        std::vector<unsigned char> input;
        for (size_t i=0; i<hex.size(); i+=2)
            input.push_back(std::stoul(hex.substr(i,2),nullptr,16));
        secp256k1_ecdsa_signature sig;
        int parsed=ecdsa_signature_parse_der_lax(&sig,input.data(),input.size());
        int high=secp256k1_ecdsa_signature_normalize(secp256k1_context_static,nullptr,&sig);
        unsigned char compact[64];
        secp256k1_ecdsa_signature_serialize_compact(secp256k1_context_static,compact,&sig);
        input.push_back(1);
        std::cout << parsed << " " << high << " " << IsValidSignatureEncoding(input) << " ";
        for (unsigned char b : compact)
            std::cout << std::hex << std::setfill('0') << std::setw(2) << (unsigned)b;
        std::cout << std::dec << "\\n";
    }
}
'''
    (build/'oracle.cpp').write_text(program)
    secp = core/'src/secp256k1'
    subprocess.run(['cmake', '-S', str(secp), '-B', str(build/'secp'),
                    '-DBUILD_SHARED_LIBS=OFF', '-DSECP256K1_BUILD_BENCHMARK=OFF',
                    '-DSECP256K1_BUILD_TESTS=OFF', '-DSECP256K1_BUILD_EXHAUSTIVE_TESTS=OFF',
                    '-DSECP256K1_BUILD_CTIME_TESTS=OFF', '-DSECP256K1_BUILD_EXAMPLES=OFF',
                    '-DCMAKE_BUILD_TYPE=Release'], check=True)
    subprocess.run(['cmake', '--build', str(build/'secp'), '-j1'], check=True)
    libraries = list((build/'secp').rglob('libsecp256k1.a'))
    if len(libraries) != 1:
        raise RuntimeError(f'Expected one static secp256k1 library: {libraries}')
    subprocess.run(['c++', '-std=c++17', '-O2', '-I', str(secp/'include'),
                    str(build/'oracle.cpp'), str(libraries[0]), '-o', str(build/'oracle')], check=True)
    inputs = list(cases())
    result = subprocess.check_output([str(build/'oracle')],
                                    input='\n'.join(raw.hex() for _, raw in inputs)+'\n', text=True)
    rows = result.splitlines()
    if len(rows) != len(inputs):
        raise RuntimeError('Oracle result count differs from input count')
    fixtures = []
    for (name, raw), row in zip(inputs, rows):
        parsed, high, strict_der, compact = row.split()
        fixtures.append({'name': name, 'der': raw.hex(),
                         'parsed': [int(compact[:64], 16), int(compact[64:], 16)] if int(parsed) else None,
                         'low_s': bool(int(parsed)) and not bool(int(high)),
                         'strict': bool(int(strict_der))})
    args.output.write_text(json.dumps({'core_commit': COMMIT,
        'pubkey_sha256': hashlib.sha256((core/'src/pubkey.cpp').read_bytes()).hexdigest(),
        'interpreter_sha256': hashlib.sha256((core/'src/script/interpreter.cpp').read_bytes()).hexdigest(),
        'cases': fixtures}, indent=2)+'\n')
    print(f'Generated {len(fixtures)} independent DER fixtures: {args.output}')


if __name__ == '__main__':
    main()
