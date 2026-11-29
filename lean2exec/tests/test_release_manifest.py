#!/usr/bin/env python3
"""Tests of the release manifest: signing, authentication, online and offline retrieval.

Keys are generated at test time in a temporary directory with `ssh-keygen -N ''`
and deleted at the end; no key or signed manifest is ever committed.

Synthetic cases (no Lean) cover acceptance offline and online and every rejection:
tampered manifest, untrusted key, wrong namespace, wrong principal, older release
(rollback), unsigned, wrong schema, duplicate keys, a trust anchor inside the
repository, invalid release names, plain HTTP to a remote host, a compromised
server, and network unavailable (online fails, offline still passes).

With --real (runs Lean: use the resource limiter on shared hosts; needs a clean
working tree), it also runs scripts/release.sh on this checkout with a test key
and checks the signed manifest against the commit's files (`git archive`), the
generated C files and the executable with verify-artifacts.

Usage: python3 tests/test_release_manifest.py [--real]
"""
import argparse
import functools
import http.server
import json
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parent
AUTH = PACKAGE / 'scripts/authenticate_manifest.py'
VERIFY = PACKAGE / '.lake/build/bin/verify-artifacts'
NAMESPACE = 'dovetail-auctions-release'
checks = 0


def expect(result, code, *needles):
    global checks
    out = result.stdout + result.stderr
    assert result.returncode == code, f'exit {result.returncode}, expected {code}:\n{out}'
    for n in needles:
        assert n in out, f'{n!r} not in output:\n{out}'
    checks += 1


def keygen(path, comment):
    subprocess.run(['ssh-keygen', '-q', '-t', 'ed25519', '-N', '', '-C', comment, '-f', str(path)], check=True)
    return Path(str(path) + '.pub').read_text().split()[:2]


def sign(key, file, namespace=NAMESPACE):
    sig = Path(str(file) + '.sig')
    sig.unlink(missing_ok=True)
    subprocess.run(['ssh-keygen', '-q', '-Y', 'sign', '-f', str(key), '-n', namespace, str(file)],
                   check=True, capture_output=True)
    return sig


def auth(tmp, release, *mode, principal='maintainer@test', signers=None):
    out = Path(tempfile.mkdtemp(dir=tmp)) / 'authenticated.json'
    result = subprocess.run([sys.executable, str(AUTH), '--release', release,
                             '--allowed-signers', str(signers or tmp / 'allowed_signers'),
                             '--principal', principal, *mode, '--out', str(out)],
                            capture_output=True, text=True)
    result.out = out
    return result


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def serve(directory):
    handler = functools.partial(QuietHandler, directory=str(directory))
    server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server


def manifest_bytes(release, **extra):
    return (json.dumps({'schema_version': 1, 'release': release, 'dovetail_commit': '0' * 40, **extra},
                       indent=1, sort_keys=True) + '\n').encode()


def synthetic(tmp):
    key = tmp / 'maintainer'
    kind, blob = keygen(key, 'maintainer@test')
    (tmp / 'allowed_signers').write_text(f'maintainer@test namespaces="{NAMESPACE}" {kind} {blob}\n')
    other = tmp / 'attacker'
    keygen(other, 'attacker@test')

    good = tmp / 'v1.2.0.json'
    good.write_bytes(manifest_bytes('v1.2.0'))
    good_sig = sign(key, good)
    r = auth(tmp, 'v1.2.0', '--offline', good, good_sig)
    expect(r, 0, 'authenticated: release v1.2.0', 'Good "dovetail-auctions-release" signature')
    assert r.out.read_bytes() == good.read_bytes()

    tampered = tmp / 'tampered.json'
    tampered.write_bytes(good.read_bytes().replace(b'0000', b'0001', 1))
    expect(auth(tmp, 'v1.2.0', '--offline', tampered, good_sig), 1, 'REJECTED', 'signature verification failed')
    forged = tmp / 'forged.json'
    forged.write_bytes(good.read_bytes())
    expect(auth(tmp, 'v1.2.0', '--offline', forged, sign(other, forged)), 1, 'signature verification failed')
    wrong_ns = tmp / 'wrong-namespace.json'
    wrong_ns.write_bytes(good.read_bytes())
    expect(auth(tmp, 'v1.2.0', '--offline', wrong_ns, sign(key, wrong_ns, 'file')), 1, 'signature verification failed')
    expect(auth(tmp, 'v1.2.0', '--offline', good, good_sig, principal='someone@else'), 1,
           'signature verification failed')
    old = tmp / 'v1.1.0.json'
    old.write_bytes(manifest_bytes('v1.1.0'))
    expect(auth(tmp, 'v1.2.0', '--offline', old, sign(key, old)), 1, "release 'v1.1.0', not the expected 'v1.2.0'")
    empty = tmp / 'empty.sig'
    empty.write_text('')
    expect(auth(tmp, 'v1.2.0', '--offline', good, empty), 1, 'unsigned manifests are never accepted')
    expect(auth(tmp, 'v1.2.0', '--offline', good, tmp / 'absent.sig'), 2, 'cannot read the signature')
    schema = tmp / 'schema.json'
    schema.write_bytes(manifest_bytes('v1.2.0', schema_version=2))
    expect(auth(tmp, 'v1.2.0', '--offline', schema, sign(key, schema)), 1, 'unsupported schema_version 2')
    dup = tmp / 'dup.json'
    dup.write_bytes(b'{"schema_version": 1, "release": "v1.2.0", "release": "v1.2.0"}\n')
    expect(auth(tmp, 'v1.2.0', '--offline', dup, sign(key, dup)), 1, 'duplicate JSON keys')
    notjson = tmp / 'notjson.json'
    notjson.write_bytes(b'release v1.2.0\n')
    expect(auth(tmp, 'v1.2.0', '--offline', notjson, sign(key, notjson)), 1, 'not valid JSON')

    with tempfile.TemporaryDirectory(prefix='.test-release-anchor-', dir=PACKAGE) as anchor_dir:
        in_repo = Path(anchor_dir) / 'allowed_signers'
        shutil.copyfile(tmp / 'allowed_signers', in_repo)
        expect(auth(tmp, 'v1.2.0', '--offline', good, good_sig, signers=in_repo), 2, 'not an independent trust anchor')
    for name in ['latest', '../v1.2.0', 'v1/2', '', '.hidden']:
        expect(auth(tmp, name, '--offline', good, good_sig), 2, 'invalid release name')
    expect(auth(tmp, 'v1.2.0', '--online', '--base-url', 'http://example.com/releases'), 2, 'must use https://')
    existing = tmp / 'exists.json'
    existing.write_text('')
    r = subprocess.run([sys.executable, str(AUTH), '--release', 'v1.2.0', '--allowed-signers',
                        str(tmp / 'allowed_signers'), '--principal', 'maintainer@test', '--offline',
                        str(good), str(good_sig), '--out', str(existing)], capture_output=True, text=True)
    expect(r, 2, '--out already exists')

    # Online: a release server laid out like GitHub release assets (BASE/RELEASE/FILE).
    site = tmp / 'site'
    (site / 'v1.2.0').mkdir(parents=True)
    shutil.copyfile(good, site / 'v1.2.0/release-manifest.json')
    shutil.copyfile(good_sig, site / 'v1.2.0/release-manifest.json.sig')
    server = serve(site)
    base = f'http://127.0.0.1:{server.server_port}'
    try:
        r = auth(tmp, 'v1.2.0', '--online', '--base-url', base)
        expect(r, 0, 'authenticated: release v1.2.0', f'{base}/v1.2.0/release-manifest.json')
        assert r.out.read_bytes() == good.read_bytes()
        expect(auth(tmp, 'v1.3.0', '--online', '--base-url', base), 2, 'online retrieval failed')
        # A compromised server serves a modified manifest with the old signature,
        # then an attacker-signed one: both are rejected.
        (site / 'v1.2.0/release-manifest.json').write_bytes(tampered.read_bytes())
        expect(auth(tmp, 'v1.2.0', '--online', '--base-url', base), 1, 'signature verification failed')
        shutil.copyfile(forged, site / 'v1.2.0/release-manifest.json')
        shutil.copyfile(Path(str(forged) + '.sig'), site / 'v1.2.0/release-manifest.json.sig')
        expect(auth(tmp, 'v1.2.0', '--online', '--base-url', base), 1, 'signature verification failed')
    finally:
        server.shutdown()
        server.server_close()
    # Network unavailable: online fails, offline with the downloaded files passes.
    expect(auth(tmp, 'v1.2.0', '--online', '--base-url', f'http://127.0.0.1:{free_port()}'), 2,
           'online retrieval failed', 'use --offline')
    expect(auth(tmp, 'v1.2.0', '--offline', good, good_sig), 0, 'authenticated')


def real(tmp):
    key = tmp / 'release-key'
    kind, blob = keygen(key, 'release@test')
    signers = tmp / 'release_signers'
    signers.write_text(f'release@test namespaces="{NAMESPACE}" {kind} {blob}\n')
    out = tmp / 'out'
    subprocess.run([str(PACKAGE / 'scripts/release.sh'), 'unreleased', str(key), str(signers), 'release@test',
                    str(out), '--allow-unreleased'], check=True, stdout=subprocess.DEVNULL)
    dest = out / 'unreleased'
    r = auth(tmp, 'unreleased', '--offline', dest / 'release-manifest.json', dest / 'release-manifest.json.sig',
             principal='release@test', signers=signers)
    expect(r, 0, 'authenticated: release unreleased')
    manifest = json.loads(r.out.read_text())
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    assert manifest['dovetail_commit'] == commit

    # The commit's files, extracted with git archive, against source_files.
    tree = tmp / 'tree'
    tree.mkdir()
    archive = subprocess.run(['git', 'archive', '--format=tar', commit], cwd=ROOT, capture_output=True, check=True)
    subprocess.run(['tar', '-x', '-C', str(tree)], input=archive.stdout, check=True)
    files = sorted(p.relative_to(tree).as_posix() for p in tree.rglob('*') if p.is_file())
    sums = subprocess.run(['sha256sum', '--', *files], cwd=tree, capture_output=True, text=True, check=True).stdout
    verify = lambda *a, stdin=None: subprocess.run([str(VERIFY), *map(str, a)], input=stdin,
                                                   capture_output=True, text=True)
    expect(verify('files', r.out, 'source_files', '-', stdin=sums), 0, f'accepted: {len(files)} files')
    (tree / 'lean2exec/DovetailAuctions/Core.lean').write_text('-- tampered\n', encoding='utf-8')
    sums2 = subprocess.run(['sha256sum', '--', *files], cwd=tree, capture_output=True, text=True, check=True).stdout
    expect(verify('files', r.out, 'source_files', '-', stdin=sums2), 1, 'different: lean2exec/DovetailAuctions/Core.lean')

    # The generated C files and the executable.
    stage = tmp / 'stage'
    subprocess.run([sys.executable, str(PACKAGE / 'scripts/c_manifest.py'), '--stage', str(stage),
                    '--out', str(tmp / 'artifacts.json')], check=True, capture_output=True)
    c_files = sorted(p.relative_to(stage).as_posix() for p in stage.rglob('*') if p.is_file())
    c_sums = subprocess.run(['sha256sum', '--', *c_files], cwd=stage, capture_output=True, text=True, check=True).stdout
    expect(verify('files', r.out, 'artifacts.c_files', '-', stdin=c_sums), 0, f'accepted: {len(c_files)} files')
    exe = subprocess.check_output(['sha256sum', str(dest / 'dovetail-auctions')], text=True)[:64]
    expect(verify('value', r.out, 'executable_sha256', exe), 0, 'accepted')
    expect(verify('value', r.out, 'lean_githash',
                  subprocess.check_output(['lean', '--githash'], cwd=PACKAGE, text=True).strip()), 0, 'accepted')
    print(f'release manifest: commit {commit[:12]}, {len(files)} source files, {len(c_files)} C files, '
          f'executable {exe}', file=sys.stderr)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--real', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='dovetail-release-test-') as tmp:
        synthetic(Path(tmp))
        if args.real:
            real(Path(tmp))
    print(f'Passed: {checks} release manifest checks.')


if __name__ == '__main__':
    main()
