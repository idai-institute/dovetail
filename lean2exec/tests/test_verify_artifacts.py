#!/usr/bin/env python3
"""Tests of the verify-artifacts executable.

Synthetic cases cover acceptance in both manifest shapes and every kind of
rejection and input error. With --real, the test also generates the artifact
manifest of the current build (this runs Lean: use the resource limiter on shared
hosts), stages the C files, and checks them, the executable hash and a tampered
copy with verify-artifacts.

Usage: python3 tests/test_verify_artifacts.py [--real]
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
VERIFY = PACKAGE / '.lake/build/bin/verify-artifacts'
checks = 0


def run(*args, stdin=None):
    return subprocess.run([str(VERIFY), *map(str, args)], text=True, input=stdin, capture_output=True)


def expect(result, code, *needles):
    global checks
    out = result.stdout + result.stderr
    assert result.returncode == code, f'exit {result.returncode}, expected {code}:\n{out}'
    for n in needles:
        assert n in out, f'{n!r} not in output:\n{out}'
    checks += 1


def sums(directory):
    files = sorted(p.relative_to(directory).as_posix() for p in Path(directory).rglob('*') if p.is_file())
    return subprocess.check_output(['sha256sum', *files], cwd=directory, text=True)


def synthetic(tmp):
    files = tmp / 'files'
    (files / 'sub').mkdir(parents=True)
    (files / 'a.c').write_text('int a;\n')
    (files / 'sub/b.c').write_text('int b;\n')
    (files / 'z.txt').write_text('')
    good = sums(files)
    digests = dict(reversed(line.split('  ', 1)) for line in good.splitlines())
    manifest = tmp / 'm.json'
    manifest.write_text(json.dumps({
        'release': 'r1',
        'objects': digests,
        'nested': {'list': [{'path': p, 'sha256': d} for p, d in reversed(list(digests.items()))]},
    }))
    (tmp / 'good').write_text(good)

    expect(run('files', manifest, 'objects', tmp / 'good'), 0, 'accepted: 3 files')
    expect(run('files', manifest, 'nested.list', tmp / 'good'), 0, 'accepted: 3 files')
    expect(run('files', manifest, 'objects', '-', stdin=good), 0, 'accepted')
    dot = ''.join(l[:66] + './' + l[66:] + '\n' for l in good.splitlines())
    expect(run('files', manifest, 'objects', '-', stdin=dot), 0, 'accepted')
    binary = ''.join(l[:65] + '*' + l[66:] + '\n' for l in good.splitlines())
    expect(run('files', manifest, 'objects', '-', stdin=binary), 0, 'accepted')

    (files / 'a.c').write_text('int a = 1;\n')
    expect(run('files', manifest, 'objects', '-', stdin=sums(files)), 1, 'different: a.c', 'REJECTED: 1 problems')
    (files / 'a.c').write_text('int a;\n')
    (files / 'extra.c').write_text('int e;\n')
    expect(run('files', manifest, 'objects', '-', stdin=sums(files)), 1, 'not in the manifest: extra.c')
    (files / 'extra.c').unlink()
    (files / 'sub/b.c').unlink()
    expect(run('files', manifest, 'objects', '-', stdin=sums(files)), 1, 'missing: sub/b.c')
    expect(run('files', manifest, 'objects', '-', stdin=good + good.splitlines()[0] + '\n'), 1,
           'listed more than once in the sha256sum output: a.c')
    expect(run('files', manifest, 'objects', '-', stdin=''), 1, 'missing: a.c', 'missing: sub/b.c', 'missing: z.txt')

    bad = json.loads(manifest.read_text())
    bad['objects']['a.c'] = bad['objects']['a.c'].upper()
    bad['nested']['list'].append(dict(bad['nested']['list'][0]))
    (tmp / 'bad.json').write_text(json.dumps(bad))
    expect(run('files', tmp / 'bad.json', 'objects', tmp / 'good'), 1, 'invalid digest in the manifest for a.c')
    expect(run('files', tmp / 'bad.json', 'nested.list', tmp / 'good'), 1, 'listed more than once in the manifest')

    expect(run('files', manifest, 'objects', '-', stdin='\\' + good), 2, 'escaped file names')
    expect(run('files', manifest, 'objects', '-', stdin='abc  a.c\n'), 2, 'not in sha256sum format')
    expect(run('files', manifest, 'nothing', tmp / 'good'), 2, "no field 'nothing'")
    expect(run('files', manifest, 'release', tmp / 'good'), 2, 'neither an object')
    (tmp / 'broken.json').write_text('{"objects": ')
    expect(run('files', tmp / 'broken.json', 'objects', tmp / 'good'), 2, 'invalid JSON')
    expect(run('files', tmp / 'absent.json', 'objects', tmp / 'good'), 2, 'absent.json')
    expect(run('files', manifest, 'objects', tmp / 'absent.sums'), 2, 'absent.sums')

    expect(run('value', manifest, 'release', 'r1'), 0, 'accepted: r1')
    expect(run('value', manifest, 'release', 'r0'), 1, 'REJECTED', 'expected r1', 'found    r0')
    expect(run('value', manifest, 'objects', 'x'), 2, 'is not a string')
    expect(run(), 2, 'usage')
    expect(run('--help'), 0, 'usage')


def real(tmp):
    stage = tmp / 'stage'
    manifest = tmp / 'artifacts.json'
    subprocess.run([sys.executable, str(PACKAGE / 'scripts/c_manifest.py'), '--stage', str(stage),
                    '--out', str(manifest)], check=True)
    count = len(json.loads(manifest.read_text())['c_files'])
    staged = sums(stage)
    expect(run('files', manifest, 'c_files', '-', stdin=staged), 0, f'accepted: {count} files')
    exe = subprocess.check_output(['sha256sum', str(PACKAGE / '.lake/build/bin/dovetail-auctions')], text=True)[:64]
    expect(run('value', manifest, 'executable_sha256', exe), 0, 'accepted')
    victim = sorted(p for p in stage.rglob('*.c') if 'dovetail/Dovetail/Examples' in p.as_posix())[0]
    with open(victim, 'a') as f:
        f.write('/* tampered */\n')
    rel = victim.relative_to(stage).as_posix()
    expect(run('files', manifest, 'c_files', '-', stdin=sums(stage)), 1, f'different: {rel}')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--real', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        synthetic(Path(tmp))
        if args.real:
            real(Path(tmp))
    print(f'Passed: {checks} verify-artifacts checks.')


if __name__ == '__main__':
    main()
