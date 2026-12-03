#!/usr/bin/env python3
"""Tests of the official verified build (scripts/build_verified.py, `lake build verified`).

Every case runs on a clone of the repository in a temporary directory, never on
the working tree. Keys are generated at test time.

Default (fast, no Lean build): the cases that must fail before any compilation.
Each checks the failing step, the exit status, and that a stale lean2exec/dist/
left from an earlier build is removed:
- missing configuration (exit 2);
- invalid signature, untrusted key, and an older release (step 2);
- a toolchain whose githash differs from the manifest, and a fake `elan` and `lean`
  first on PATH (step 3); a fake `lean` alone on PATH is ignored;
- network unavailable in online mode (step 2);
- a commit that is not in the repository (step 4);
- the signed sources differ from the commit: a changed implementation, a changed
  proof, a changed build script, a changed lock file, a changed lean-toolchain, a
  missing and an extra file,
  and a changed executable bit (step 4).

--full (runs Lean for a long time: use the resource limiter; needs a clean,
built working tree): produces a real signed release manifest of HEAD with
scripts/release.sh, runs the verified build offline in a clone, and checks that
lean2exec/dist/dovetail-auctions has the signed hash, equals the working-tree
build and passes the user guide's examples. Then a manifest signed with a wrong
hash for one Mathlib artifact must fail at step 5 and leave dist/ empty.

Usage: python3 tests/test_build_verified.py [--full]
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parent
NAMESPACE = 'dovetail-auctions-release'
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


def keygen(path, comment):
    subprocess.run(['ssh-keygen', '-q', '-t', 'ed25519', '-N', '', '-C', comment, '-f', str(path)], check=True)
    return Path(str(path) + '.pub').read_text().split()[:2]


def sign(key, file):
    sig = Path(str(file) + '.sig')
    sig.unlink(missing_ok=True)
    subprocess.run(['ssh-keygen', '-q', '-Y', 'sign', '-f', str(key), '-n', NAMESPACE, str(file)],
                   check=True, capture_output=True)
    return sig


def clone(tmp, name):
    """A clone of the committed repository. Its working tree gets this checkout's
    scripts, which run the first steps; the verified build itself only uses the
    commit (git archive), so this changes nothing it checks."""
    dest = tmp / name
    subprocess.run(['git', 'clone', '-q', '--no-local', str(ROOT), str(dest)], check=True)
    for f in (PACKAGE / 'scripts').iterdir():
        if f.is_file():
            shutil.copy2(f, dest / 'lean2exec/scripts' / f.name)
    return dest


def build(repo, tmp, manifest, sig, release='v9.0.0', extra=None, timeout=None, signers=None):
    env = {k: v for k, v in os.environ.items() if k in ('HOME', 'USER', 'PATH', 'LANG', 'LEAN_NUM_THREADS')}
    env.update({'DOVETAIL_RELEASE': release, 'DOVETAIL_ALLOWED_SIGNERS': str(signers or tmp / 'allowed_signers'),
                'DOVETAIL_PRINCIPAL': 'maintainer@test', 'DOVETAIL_MANIFEST': str(manifest),
                'DOVETAIL_SIGNATURE': str(sig), 'DOVETAIL_WORK_PARENT': str(tmp / 'work'),
                'DOVETAIL_PACKAGES': str(ROOT / '.lake/packages')})
    env.update(extra or {})
    return subprocess.run([sys.executable, str(repo / 'lean2exec/scripts/build_verified.py')], env=env,
                          capture_output=True, text=True, timeout=timeout)


def expect_failure(result, code, *needles, repo=None):
    out = result.stdout + result.stderr
    assert result.returncode == code, f'exit {result.returncode}, expected {code}:\n{out}'
    for n in needles:
        assert n in out, f'{n!r} not in output:\n{out}'
    if repo is not None:
        ok(not (repo / 'lean2exec/dist').exists(), f'dist/ removed after: {needles}')
    ok(True, needles)


def stale_dist(repo):
    dist = repo / 'lean2exec/dist'
    dist.mkdir(exist_ok=True)
    (dist / 'dovetail-auctions').write_text('#!/bin/sh\necho stale\n')


def source_manifest(repo, release='v9.0.0', **overrides):
    """A manifest with the commit and source part of a real one (no artifacts)."""
    commit = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    files, executables = source_files(repo, commit)
    githash = subprocess.check_output(['lean', '--githash'], cwd=PACKAGE, text=True).strip()
    m = {'schema_version': 1, 'release': release, 'dovetail_commit': commit,
         'toolchain': (repo / 'lean-toolchain').read_text().strip(), 'lean_githash': githash,
         'source_files': [{'path': p, 'sha256': d} for p, d in sorted(files.items())],
         'executable_source_files': executables}
    m.update(overrides)
    return m


def source_files(repo, commit):
    import io
    import tarfile
    archive = subprocess.run(['git', '-C', str(repo), 'archive', '--format=tar', commit], capture_output=True,
                             check=True).stdout
    files, executables = {}, []
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for member in tar:
            if member.isfile():
                files[member.name] = hashlib.sha256(tar.extractfile(member).read()).hexdigest()
                if member.mode & 0o111:
                    executables.append(member.name)
    return files, sorted(executables)


def write(tmp, name, manifest, key):
    path = tmp / f'{name}.json'
    path.write_text(json.dumps(manifest, indent=1, sort_keys=True) + '\n')
    return path, sign(key, path)


def fast(tmp):
    key = tmp / 'maintainer'
    kind, blob = keygen(key, 'maintainer@test')
    (tmp / 'allowed_signers').write_text(f'maintainer@test namespaces="{NAMESPACE}" {kind} {blob}\n')
    other = tmp / 'attacker'
    keygen(other, 'attacker@test')
    repo = clone(tmp, 'repo')
    good = source_manifest(repo)
    m, s = write(tmp, 'good', good, key)

    stale_dist(repo)
    r = build(repo, tmp, m, s, extra={'DOVETAIL_PRINCIPAL': ''})
    expect_failure(r, 2, 'VERIFIED BUILD NOT STARTED', 'DOVETAIL_PRINCIPAL', repo=repo)

    stale_dist(repo)
    forged = tmp / 'forged.json'
    shutil.copyfile(m, forged)
    expect_failure(build(repo, tmp, forged, sign(other, forged)), 1, 'step 2 (authenticate the release manifest)',
                   'signature verification failed', repo=repo)
    tampered = tmp / 'tampered.json'
    tampered.write_text(m.read_text().replace('"v9.0.0"', '"v9.0.1"'))
    expect_failure(build(repo, tmp, tampered, s), 1, 'step 2', 'signature verification failed', repo=repo)
    old, old_sig = write(tmp, 'old', source_manifest(repo, release='v8.0.0'), key)
    expect_failure(build(repo, tmp, old, old_sig), 1, 'step 2', "not the expected 'v9.0.0'", repo=repo)

    stale_dist(repo)
    wrong, wrong_sig = write(tmp, 'githash', dict(good, lean_githash='0' * 40), key)
    expect_failure(build(repo, tmp, wrong, wrong_sig), 1, 'step 3 (pin the toolchain)', 'the manifest requires',
                   repo=repo)
    # keep: A fake toolchain first on PATH. A fake `lean` alone is ignored: the build
    # resolves the toolchain through elan's own `lean`, so it passes step 3 here and
    # stops at step 5 (this synthetic manifest has no build artifacts). A fake
    # `elan` with its `lean` resolves to a fake toolchain whose githash differs.
    fake = tmp / 'fake-toolchain'
    (fake / 'bin').mkdir(parents=True)
    (fake / 'prefix/bin').mkdir(parents=True)
    (fake / 'prefix/bin/lean').write_text(f'#!/bin/sh\necho {"0" * 40}\n')
    (fake / 'bin/lean').write_text(f'#!/bin/sh\necho {fake / "prefix"}\n')
    (fake / 'bin/elan').write_text('#!/bin/sh\nexit 0\n')
    for f in ('prefix/bin/lean', 'bin/lean', 'bin/elan'):
        os.chmod(fake / f, 0o755)
    lean_only = tmp / 'fake-lean-only'
    lean_only.mkdir()
    shutil.copy2(fake / 'bin/lean', lean_only / 'lean')
    stale_dist(repo)
    r = build(repo, tmp, m, s, extra={'PATH': f'{lean_only}:{os.environ["PATH"]}'})
    expect_failure(r, 1, '[4/9]', 'step 5 (copy and check the prebuilt dependencies)', repo=repo)
    stale_dist(repo)
    expect_failure(build(repo, tmp, m, s, extra={'PATH': f'{fake / "bin"}:{os.environ["PATH"]}'}), 1,
                   'step 3 (pin the toolchain)', f'--githash is {"0" * 40!r}', repo=repo)

    # keep: Network unavailable: online retrieval fails (nothing listens on the port);
    # offline mode with the same files works (the cases above, and --full).
    stale_dist(repo)
    expect_failure(build(repo, tmp, m, s, extra={'DOVETAIL_MANIFEST': '', 'DOVETAIL_SIGNATURE': '',
                                                  'DOVETAIL_RELEASE_URL': 'http://127.0.0.1:9'}),
                   1, 'step 2 (authenticate the release manifest)', 'online retrieval failed', repo=repo)

    absent, absent_sig = write(tmp, 'absent', dict(good, dovetail_commit='f' * 40), key)
    expect_failure(build(repo, tmp, absent, absent_sig), 1, 'step 4', 'is not in this repository', repo=repo)

    def changed(name, path, how):
        entries = [dict(e) for e in good['source_files']]
        if how == 'digest':
            for e in entries:
                if e['path'] == path:
                    e['sha256'] = '0' * 64
            expect = f'different: {path}'
        elif how == 'drop':
            entries = [e for e in entries if e['path'] != path]
            expect = f'not in the manifest: {path}'
        else:
            entries.append({'path': path, 'sha256': '0' * 64})
            expect = f'missing from the commit: {path}'
        mf, sf = write(tmp, name, dict(good, source_files=entries), key)
        stale_dist(repo)
        expect_failure(build(repo, tmp, mf, sf), 1, 'step 4 (extract and check the sources)', expect, repo=repo)

    changed('impl', 'Dovetail/Examples/UseCases/ProcurementCore.lean', 'digest')
    changed('proof', 'Dovetail/Mechanisms/Combinatorial/Allocation.lean', 'digest')
    changed('script', 'lean2exec/scripts/c_manifest.py', 'digest')
    changed('verifier', 'lean2exec/DovetailAuctions/Verify/Manifest.lean', 'digest')
    changed('lock', 'lake-manifest.json', 'digest')
    changed('toolchain-file', 'lean-toolchain', 'digest')
    changed('extra', 'lean2exec/Main.lean', 'drop')
    changed('missing', 'lean2exec/DovetailAuctions/Extra.lean', 'add')
    bits, bits_sig = write(tmp, 'bits', dict(good, executable_source_files=[]), key)
    expect_failure(build(repo, tmp, bits, bits_sig), 1, 'executable bit differs: lean2exec/tests/determinism.sh',
                   repo=repo)
    ok(not any((tmp / 'work').iterdir()), 'no build directory left behind')


def full(tmp, keys):
    # keep: The signing key, the trust anchor and the release files must be outside the
    # repository (release.sh and authenticate_manifest.py refuse them inside), so
    # they live in a system temporary directory; the large build directory stays
    # under lean2exec/.lake.
    key = keys / 'release-key'
    kind, blob = keygen(key, 'maintainer@test')
    signers = keys / 'allowed_signers'
    signers.write_text(f'maintainer@test namespaces="{NAMESPACE}" {kind} {blob}\n')
    out = keys / 'release'
    subprocess.run([str(PACKAGE / 'scripts/release.sh'), 'unreleased', str(key), str(signers),
                    'maintainer@test', str(out), '--allow-unreleased'], check=True, stdout=subprocess.DEVNULL)
    m, s = out / 'unreleased/release-manifest.json', out / 'unreleased/release-manifest.json.sig'
    signed = json.loads(m.read_text())

    repo = clone(tmp, 'repo-full')
    stale_dist(repo)
    r = build(repo, tmp, m, s, release='unreleased', signers=signers)
    print(r.stdout[-6000:], file=sys.stderr)
    assert r.returncode == 0, f'verified build failed:\n{r.stdout[-3000:]}\n{r.stderr[-3000:]}'
    exe = repo / 'lean2exec/dist/dovetail-auctions'
    digest = hashlib.sha256(exe.read_bytes()).hexdigest()
    ok(digest == signed['executable_sha256'], 'dist executable has the signed hash')
    ok(digest == hashlib.sha256((PACKAGE / '.lake/build/bin/dovetail-auctions').read_bytes()).hexdigest(),
       'dist executable equals the working-tree build')
    ok((repo / 'lean2exec/dist/release-manifest.json').read_bytes() == m.read_bytes(), 'dist has the manifest')
    for step in range(1, 10):
        ok(f'[{step}/9]' in r.stdout, f'step {step} reported')
    ok('leanchecker:' in r.stdout and 'Theorem-to-code linkage: 92 citations' in r.stdout, 'audit and leanchecker')
    guide = subprocess.run([sys.executable, str(PACKAGE / 'tests/test_user_guide.py'), '--binary', str(exe)],
                           capture_output=True, text=True)
    ok(guide.returncode == 0, f'user guide examples on the verified executable:\n{guide.stdout}{guide.stderr}')

    # keep: A signed manifest with a wrong hash for one prebuilt Mathlib artifact: the
    # build fails at step 5, and dist/, which holds the previous good build, is
    # emptied. (Failures after the Lean build, such as a wrong executable hash, are
    # in the step-11 tamper suite, which reuses one build for all of them.)
    deps = dict(signed['artifacts']['dependency_artifacts'])
    victim = sorted(k for k in deps if k.startswith('mathlib/'))[0]
    deps[victim] = '0' * 64
    wrong = dict(signed, artifacts=dict(signed['artifacts'], dependency_artifacts=deps))
    wm, ws = write(keys, 'wrong-dependency', wrong, key)
    r = build(repo, tmp, wm, ws, release='unreleased', signers=signers)
    expect_failure(r, 1, 'step 5 (copy and check the prebuilt dependencies)', f'different: {victim}', repo=repo)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='dovetail-verified-test-', dir=PACKAGE / '.lake') as tmp:
        tmp = Path(tmp)
        (tmp / 'work').mkdir()
        try:
            fast(tmp)
            if args.full:
                with tempfile.TemporaryDirectory(prefix='dovetail-verified-keys-') as keys:
                    full(tmp, Path(keys))
        finally:
            for d, dirs, _ in os.walk(tmp):
                for x in dirs:
                    os.chmod(Path(d) / x, 0o700)
    print(f'Passed: {checks} verified build checks.')


if __name__ == '__main__':
    main()
