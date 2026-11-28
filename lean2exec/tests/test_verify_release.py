#!/usr/bin/env python3
"""Tests of the independent release verifier (scripts/verify_release.sh).

Every case runs on a clone of the repository in a temporary directory, never on
the working tree. Keys are generated at test time, outside the repository.

Default (fast, no Lean): releases are built from the clone's real commit (every
file and digest is real) with placeholder build artifacts, through
scripts/verification_files.py and a signed SHA256SUMS, as release.sh does. Checks:
- a good release passes, alone and with --checkout;
- --checkout rejects a changed tracked file (a proof, the build script, the
  verifier) and an extra untracked file;
- step 1: a signature by an untrusted key, a wrong namespace, a missing signature;
- step 2: an asset changed after signing, a missing asset, an unexpected
  SHA256SUMS line, a required file not listed;
- step 3: an older release, a manifest that is not the one the files came from,
  a malformed release-info.txt;
- step 4: an executable that differs from the signed hash;
- step 5: a commit absent from the clone; signed sources that differ from the
  commit (implementation, proof, verifier, build script, lean-toolchain, lock
  file, a missing and an extra file) and a wrong executable bit;
- usage errors (exit 2): "latest", a trust anchor inside the repository.

--full (runs Lean for a long time: use the resource limiter; needs a clean,
built working tree): scripts/release.sh signs a real release of HEAD (it runs
verify_release.sh --checkout itself), then verify_release.sh --build rebuilds the
executable from the signed commit and must reproduce the signed hash.

Usage: python3 tests/test_verify_release.py [--full]
"""
import argparse
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parent
SCRIPTS = PACKAGE / 'scripts'
NAMESPACE = 'dovetail-auctions-release'
PRINCIPAL = 'maintainer@test'
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


def keygen(path, comment):
    subprocess.run(['ssh-keygen', '-q', '-t', 'ed25519', '-N', '', '-C', comment, '-f', str(path)], check=True)
    return Path(str(path) + '.pub').read_text().split()[:2]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def commit_files(repo):
    commit = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    tar_bytes = subprocess.check_output(['git', '-C', str(repo), 'archive', '--format=tar', commit])
    files, executables = {}, []
    with tarfile.open(fileobj=io.BytesIO(tar_bytes)) as tar:
        for m in tar:
            if m.isfile():
                files[m.name] = sha(tar.extractfile(m).read())
                if m.mode & 0o111:
                    executables.append(m.name)
    return commit, files, sorted(executables)


def base_manifest(repo, exe_bytes):
    commit, files, executables = commit_files(repo)
    fake = '1' * 64
    return {
        'schema_version': 1, 'release': 'v9.0.0', 'dovetail_commit': commit,
        'toolchain': (repo / 'lean-toolchain').read_text().strip(), 'lean_githash': 'a' * 40,
        'source_files': [{'path': p, 'sha256': files[p]} for p in sorted(files)],
        'executable_source_files': executables,
        'lean_source_sha256': fake, 'generated_c_sha256': fake, 'executable_sha256': sha(exe_bytes),
        'artifacts': {'dependency_artifacts': {'mathlib/Mathlib/X.olean': fake},
                      'toolchain_libs': {'$LEAN_PREFIX/lib/lean/libleanrt.a': fake},
                      'c_files': [{'path': 'dovetail/Dovetail.c', 'sha256': fake}],
                      'compile_command': ['$LEAN_PREFIX/bin/clang', '-c', '-o', '$OUT', '$SRC'],
                      'link_command': ['$LEAN_PREFIX/bin/clang', '-o', '$OUT', '@$RSP'],
                      'link_args': ['-lm'], 'link_order': ['dovetail/Dovetail.c']},
    }


def sign(key, file, namespace=NAMESPACE):
    sig = Path(str(file) + '.sig')
    sig.unlink(missing_ok=True)
    subprocess.run(['ssh-keygen', '-q', '-Y', 'sign', '-f', str(key), '-n', namespace, str(file)],
                   check=True, capture_output=True)


def sums(assets):
    names = sorted(p.name for p in assets.iterdir() if p.name not in ('SHA256SUMS', 'SHA256SUMS.sig'))
    (assets / 'SHA256SUMS').write_text(''.join(f'{sha((assets / n).read_bytes())}  {n}\n' for n in names))


def release(keys, name, manifest, key, exe_bytes, edit=None, namespace=NAMESPACE):
    """Assets as release.sh writes them; `edit(assets)` runs before SHA256SUMS is signed."""
    assets = keys / name
    assets.mkdir()
    (assets / 'release-manifest.json').write_text(json.dumps(manifest, indent=1, sort_keys=True) + '\n')
    (assets / 'dovetail-auctions').write_bytes(exe_bytes)
    sign(key, assets / 'release-manifest.json')
    subprocess.run([sys.executable, '-I', str(SCRIPTS / 'verification_files.py'),
                    str(assets / 'release-manifest.json'), str(assets)], check=True, capture_output=True)
    shutil.copy2(SCRIPTS / 'verify_release.sh', assets / 'verify_release.sh')
    if edit:
        edit(assets)
    sums(assets)
    sign(key, assets / 'SHA256SUMS', namespace)
    return assets


def verify(release_name, signers, assets, repo, *extra):
    return subprocess.run(['bash', str(SCRIPTS / 'verify_release.sh'), release_name, str(signers), PRINCIPAL,
                           str(assets), str(repo), *extra], capture_output=True, text=True,
                          env={'PATH': os.environ['PATH'], 'HOME': os.environ['HOME']})


def passes(r, what):
    ok(r.returncode == 0 and 'RELEASE VERIFIED' in r.stdout, f'{what} should pass:\n{r.stdout}\n{r.stderr}')


def fails(r, step, text, what, code=1):
    out = r.stdout + r.stderr
    ok(r.returncode == code, f'{what}: exit {r.returncode}, expected {code}:\n{out}')
    if step:
        ok(f'FAILED at {step}:' in r.stderr, f'{what}: not failed at step {step}:\n{out}')
    ok(text in out, f'{what}: {text!r} not in output:\n{out}')
    ok('RELEASE VERIFIED' not in r.stdout, f'{what}: reported as verified')


def fast(tmp, keys):
    repo = tmp / 'repo'
    subprocess.run(['git', 'clone', '-q', '--no-local', str(ROOT), str(repo)], check=True)
    key, other = keys / 'release-key', keys / 'other-key'
    kind, blob = keygen(key, PRINCIPAL)
    keygen(other, PRINCIPAL)
    signers = keys / 'allowed_signers'
    signers.write_text(f'{PRINCIPAL} namespaces="{NAMESPACE}" {kind} {blob}\n')
    exe = b'\x7fELF placeholder executable\n'
    good = base_manifest(repo, exe)
    n = [0]

    def make(manifest=None, edit=None, signing_key=key, namespace=NAMESPACE):
        n[0] += 1
        return release(keys, f'r{n[0]}', manifest or good, signing_key, exe, edit, namespace)

    g = make()
    passes(verify('v9.0.0', signers, g, repo), 'good release')
    passes(verify('v9.0.0', signers, g, repo, '--checkout'), 'good release, clean checkout')
    ok(len((g / 'SHA256SUMS').read_text().splitlines()) == 14, 'SHA256SUMS lists 14 assets')

    worktree = tmp / 'linked-worktree'
    subprocess.run(['git', '-C', str(repo), 'worktree', 'add', '--quiet', '--detach',
                    str(worktree), 'HEAD'], check=True)
    ok((worktree / '.git').is_file(), 'linked checkout uses a Git metadata file')
    passes(verify('v9.0.0', signers, g, worktree, '--checkout'), 'clean linked checkout')
    (worktree / 'Dovetail/Extra.lean').write_text('theorem extra : True := trivial\n')
    fails(verify('v9.0.0', signers, g, worktree, '--checkout'), 6,
          'not in the release: Dovetail/Extra.lean', 'extra file in linked checkout')
    subprocess.run(['git', '-C', str(repo), 'worktree', 'remove', '--force', str(worktree)], check=True)

    # --checkout: the working tree must be exactly the release.
    victim = repo / 'Dovetail/Mechanisms/Combinatorial/Allocation.lean'
    original = victim.read_bytes()
    victim.write_bytes(original + b'\n')
    fails(verify('v9.0.0', signers, g, repo, '--checkout'), 6, 'Allocation.lean', 'changed tracked file')
    victim.write_bytes(original)
    (repo / 'Dovetail/Extra.lean').write_text('theorem extra : True := trivial\n')
    fails(verify('v9.0.0', signers, g, repo, '--checkout'), 6, 'not in the release: Dovetail/Extra.lean',
          'extra untracked file')
    (repo / 'Dovetail/Extra.lean').unlink()
    for path in ('lean2exec/scripts/build_verified.py', 'lean2exec/DovetailAuctions/Verify/Manifest.lean'):
        f = repo / path
        original = f.read_bytes()
        f.write_bytes(original.replace(b'sha256', b'sha1', 1))
        fails(verify('v9.0.0', signers, g, repo, '--checkout'), 6, path, f'changed {path} in the checkout')
        f.write_bytes(original)
    passes(verify('v9.0.0', signers, g, repo, '--checkout'), 'restored checkout')

    # Step 1: the signature.
    fails(verify('v9.0.0', signers, make(signing_key=other), repo), 1, 'Could not verify signature',
          'untrusted key')
    fails(verify('v9.0.0', signers, make(namespace='file'), repo), 1, 'Could not verify signature',
          'wrong namespace')
    nosig = make()
    (nosig / 'SHA256SUMS.sig').unlink()
    fails(verify('v9.0.0', signers, nosig, repo), 1, 'SHA256SUMS or SHA256SUMS.sig missing', 'missing signature')

    # Step 2: the assets against SHA256SUMS.
    t = make()
    with open(t / 'sources.sha256', 'a') as f:
        f.write(f'{"0" * 64}  lean2exec/Forged.lean\n')
    fails(verify('v9.0.0', signers, t, repo), 2, 'an asset differs from SHA256SUMS', 'asset changed after signing')
    m = make()
    (m / 'c-files.sha256').unlink()
    fails(verify('v9.0.0', signers, m, repo), 2, 'asset missing: c-files.sha256', 'missing asset')
    fails(verify('v9.0.0', signers, make(edit=lambda a: (a / 'link-order.txt').unlink()), repo), 2,
          'SHA256SUMS does not list link-order.txt', 'required file not listed')

    def odd_line(a):
        (a / 'notes txt').write_text('x\n')
    fails(verify('v9.0.0', signers, make(edit=odd_line), repo), 2, 'SHA256SUMS has an unexpected line',
          'unexpected asset name')

    # Step 3: release name and binding.
    fails(verify('v9.0.1', signers, g, repo), 3, "the signed release is 'v9.0.0', not the expected 'v9.0.1'",
          'older release')

    def other_manifest(a):
        (a / 'release-manifest.json').write_text('{}\n')
    fails(verify('v9.0.0', signers, make(edit=other_manifest), repo), 3,
          'release-manifest.json is not the manifest these files were derived from', 'unbound manifest')

    def duplicate_key(a):
        with open(a / 'release-info.txt', 'a') as f:
            f.write('release v9.0.1\n')
    fails(verify('v9.0.0', signers, make(edit=duplicate_key), repo), 3, 'release-info.txt: malformed line',
          'duplicate release-info key')

    # Step 4: the executable.
    fails(verify('v9.0.0', signers, make(edit=lambda a: (a / 'dovetail-auctions').write_bytes(b'other\n')), repo),
          4, 'dovetail-auctions differs from executable_sha256', 'changed executable')

    # Step 5: the signed commit.
    fails(verify('v9.0.0', signers, make(dict(good, dovetail_commit='0123456789' * 4)), repo), 5,
          'is not in', 'absent commit')

    def changed(path, how):
        entries = [dict(e) for e in good['source_files']]
        if how == 'digest':
            e = next(e for e in entries if e['path'] == path)
            e['sha256'] = '0' * 64
            expect = path
        elif how == 'drop':
            entries = [e for e in entries if e['path'] != path]
            expect = f'not in the release: {path}'
        else:
            entries.append({'path': path, 'sha256': '0' * 64})
            entries.sort(key=lambda e: e['path'])
            expect = path
        fails(verify('v9.0.0', signers, make(dict(good, source_files=entries)), repo), 5, expect,
              f'signed sources: {how} {path}')

    changed('Dovetail/Examples/UseCases/ProcurementCore.lean', 'digest')
    changed('Dovetail/Mechanisms/Combinatorial/Allocation.lean', 'digest')
    changed('lean2exec/DovetailAuctions/Verify/Manifest.lean', 'digest')
    changed('lean2exec/scripts/build_verified.py', 'digest')
    changed('lean-toolchain', 'digest')
    changed('lake-manifest.json', 'digest')
    changed('lean2exec/Main.lean', 'drop')
    changed('lean2exec/DovetailAuctions/Extra.lean', 'add')
    fails(verify('v9.0.0', signers, make(dict(good, executable_source_files=[])), repo), 5,
          'executable bits differ', 'executable bits')

    # Usage errors.
    fails(verify('latest', signers, g, repo), None, 'name one specific release', '"latest"', code=2)
    inside = repo / 'allowed_signers'
    shutil.copy2(signers, inside)
    fails(verify('v9.0.0', inside, g, repo), None, 'not an independent trust anchor', 'anchor inside the repository',
          code=2)


def full(tmp, keys):
    key = keys / 'release-key'
    kind, blob = keygen(key, PRINCIPAL)
    signers = keys / 'allowed_signers'
    signers.write_text(f'{PRINCIPAL} namespaces="{NAMESPACE}" {kind} {blob}\n')
    out = keys / 'release'
    r = subprocess.run([str(SCRIPTS / 'release.sh'), 'unreleased', str(key), str(signers), PRINCIPAL, str(out),
                        '--allow-unreleased'], capture_output=True, text=True)
    ok(r.returncode == 0, f'release.sh failed:\n{r.stdout[-3000:]}\n{r.stderr[-3000:]}')
    ok('RELEASE VERIFIED: unreleased' in r.stdout, 'release.sh ran verify_release.sh on its own release')
    assets = out / 'unreleased'
    ok(len((assets / 'SHA256SUMS').read_text().splitlines()) == 14, 'the real release has 14 signed assets')
    signed = json.loads((assets / 'release-manifest.json').read_text())

    repo = tmp / 'repo-full'
    subprocess.run(['git', 'clone', '-q', '--no-local', str(ROOT), str(repo)], check=True)
    work = tmp / 'work'
    r = subprocess.run(['bash', str(assets / 'verify_release.sh'), 'unreleased', str(signers), PRINCIPAL,
                        str(assets), str(repo), '--checkout', '--build', str(work), str(ROOT / '.lake/packages')],
                       capture_output=True, text=True,
                       env={k: v for k, v in os.environ.items() if k in ('HOME', 'PATH', 'LEAN_NUM_THREADS')})
    print(r.stdout[-5000:], file=sys.stderr)
    ok(r.returncode == 0 and 'rebuilt executable' in r.stdout, f'verify --build failed:\n{r.stdout[-3000:]}\n'
       f'{r.stderr[-3000:]}')
    for step in range(1, 8):
        ok(f'[{step}] ' in r.stdout, f'step {step} reported')
    ok('leanchecker replayed 76 modules' in r.stdout, 'leanchecker ran')
    ok('Theorem-to-code linkage: 92 citations' in r.stdout, 'the repository audit ran')
    rebuilt = sha((work / 'dovetail-auctions').read_bytes())
    ok(rebuilt == signed['executable_sha256'], 'the independently rebuilt executable has the signed hash')
    ok(not any(p.name.startswith('verify-release.') for p in work.iterdir()), 'no build directory left behind')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='dovetail-verify-release-test-', dir=PACKAGE / '.lake') as tmp, \
            tempfile.TemporaryDirectory(prefix='dovetail-verify-release-keys-') as keys:
        tmp, keys = Path(tmp), Path(keys)
        try:
            (keys / 'fast').mkdir()
            fast(tmp, keys / 'fast')
            if args.full:
                (keys / 'full').mkdir()
                full(tmp, keys / 'full')
        finally:
            for d, dirs, _ in os.walk(tmp):
                for x in dirs:
                    os.chmod(Path(d) / x, 0o700)
    print(f'Passed: {checks} release verification checks.')


if __name__ == '__main__':
    main()
