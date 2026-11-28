#!/usr/bin/env python3
"""Tamper tests that need a real signed release and a Lean build.

These are the cases of PLAN.md section 10 that only fail after the build has started:
4 (changed generated C), 8 (wrong reference hash), 10 (missing or extra C file), 12
(dist/ emptied after a failure) and 13 (forged dependency artifact in the cache). The
cases that fail before any build are in test_build_verified.py and
test_verify_release.py.

Runs Lean for about 70 minutes: use the resource limiter. Needs a clean, built working
tree. Every build runs on a clone; keys are generated at test time outside the
repository.

Setup: scripts/release.sh signs a real release of HEAD with a test key. The builds use
a private dependency cache: a hard-link farm of .lake/packages (`cp -al`). A cache file
is forged by replacing the farm's link with a new file, so the real cache is never
written.

Cases, each after a stale lean2exec/dist/ that must be removed:
a. A forged Mathlib .olean in the cache. `lake build verified` fails at step 5, and
   verify_release.sh --build fails at its dependency check (a few minutes each).
b. Generated C. The cache has a forged Mathlib C file, and the manifest is re-signed
   with one C file dropped and one nonexistent C file added. The build fails at step 7,
   and the check reports all three problems (about 15 minutes).
c. A manifest re-signed with a wrong executable hash. Every earlier check passes, and
   step 9 fails (about 30 minutes).

Usage: python3 tests/test_tamper.py
"""
import hashlib
import json
import os
import subprocess
import sys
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


def sha(data):
    return hashlib.sha256(data).hexdigest()


def aggregate(pairs):
    return sha(''.join(f'{p}\0{h}\n' for p, h in sorted(pairs)).encode())


def sign(key, path, manifest):
    path.write_text(json.dumps(manifest, indent=1, sort_keys=True) + '\n')
    subprocess.run(['ssh-keygen', '-q', '-Y', 'sign', '-f', str(key), '-n', NAMESPACE, str(path)],
                   check=True, capture_output=True)
    return path, Path(str(path) + '.sig')


def forge(farm, rel, extra=b'\n/* forged */\n'):
    """Replace the farm's hard link with a new, different file (same mtime); the
    original, shared with the real cache, is never opened for writing."""
    f = farm / rel
    st = f.stat()
    data = f.read_bytes() + extra
    f.unlink()
    f.write_bytes(data)
    os.utime(f, ns=(st.st_atime_ns, st.st_mtime_ns))


def restore(farm, rel):
    (farm / rel).unlink()
    os.link(ROOT / '.lake/packages' / rel, farm / rel)


def stale_dist(repo):
    dist = repo / 'lean2exec/dist'
    dist.mkdir(exist_ok=True)
    (dist / 'dovetail-auctions').write_text('#!/bin/sh\necho stale\n')


def build(repo, work, signers, manifest, sig, packages):
    env = {k: v for k, v in os.environ.items() if k in ('HOME', 'USER', 'PATH', 'LANG', 'LEAN_NUM_THREADS')}
    env.update({'DOVETAIL_RELEASE': 'unreleased', 'DOVETAIL_ALLOWED_SIGNERS': str(signers),
                'DOVETAIL_PRINCIPAL': PRINCIPAL, 'DOVETAIL_MANIFEST': str(manifest), 'DOVETAIL_SIGNATURE': str(sig),
                'DOVETAIL_WORK_PARENT': str(work), 'DOVETAIL_PACKAGES': str(packages)})
    return subprocess.run(['lake', 'build', 'verified'], cwd=repo / 'lean2exec', env=env, capture_output=True,
                          text=True)


def failed(r, repo, step, *needles):
    out = r.stdout + r.stderr
    ok(r.returncode != 0, f'expected a failure at step {step}:\n{out[-4000:]}')
    ok(f'VERIFIED BUILD FAILED at step {step} ' in out, f'not failed at step {step}:\n{out[-4000:]}')
    for n in needles:
        ok(n in out, f'{n!r} not in the output:\n{out[-4000:]}')
    ok(not (repo / 'lean2exec/dist').exists(), 'dist/ removed after the failure')
    ok('VERIFIED BUILD SUCCEEDED' not in out, 'reported success')


def main():
    if len(sys.argv) != 1:
        raise SystemExit(__doc__)
    with tempfile.TemporaryDirectory(prefix='dovetail-tamper-test-', dir=PACKAGE / '.lake') as tmp, \
            tempfile.TemporaryDirectory(prefix='dovetail-tamper-keys-') as keys:
        tmp, keys = Path(tmp), Path(keys)
        key = keys / 'release-key'
        subprocess.run(['ssh-keygen', '-q', '-t', 'ed25519', '-N', '', '-C', PRINCIPAL, '-f', str(key)], check=True)
        kind, blob = Path(str(key) + '.pub').read_text().split()[:2]
        signers = keys / 'allowed_signers'
        signers.write_text(f'{PRINCIPAL} namespaces="{NAMESPACE}" {kind} {blob}\n')
        r = subprocess.run([str(SCRIPTS / 'release.sh'), 'unreleased', str(key), str(signers), PRINCIPAL,
                            str(keys / 'release'), '--allow-unreleased'], capture_output=True, text=True)
        ok(r.returncode == 0, f'release.sh failed:\n{r.stdout[-3000:]}\n{r.stderr[-3000:]}')
        assets = keys / 'release/unreleased'
        signed = json.loads((assets / 'release-manifest.json').read_text())
        print('release signed', file=sys.stderr)

        farm = tmp / 'packages'
        subprocess.run(['cp', '-al', str(ROOT / '.lake/packages'), str(farm)], check=True)
        repo = tmp / 'repo'
        subprocess.run(['git', 'clone', '-q', '--no-local', str(ROOT), str(repo)], check=True)
        work = tmp / 'work'
        work.mkdir()

        # keep: a. Forged prebuilt artifact in the dependency cache.
        victim = sorted(k for k in signed['artifacts']['dependency_artifacts'] if k.startswith('mathlib/')
                        and k.endswith('.olean'))[0]
        package, rel = victim.split('/', 1)
        olean = f'{package}/.lake/build/lib/lean/{rel}'
        forge(farm, olean)
        stale_dist(repo)
        r = build(repo, work, signers, assets / 'release-manifest.json', assets / 'release-manifest.json.sig', farm)
        failed(r, repo, 5, f'different: {victim}')
        v = subprocess.run(['bash', str(assets / 'verify_release.sh'), 'unreleased', str(signers), PRINCIPAL,
                            str(assets), str(repo), '--build', str(work), str(farm)], capture_output=True, text=True)
        ok(v.returncode == 1 and 'RELEASE VERIFICATION FAILED at 7: prebuilt dependencies differ' in v.stderr
           and f'.lake/packages/{olean}' in v.stderr, f'verify_release.sh with a forged .olean:\n{v.stdout}\n{v.stderr}')
        restore(farm, olean)
        print('case a (forged .olean) done', file=sys.stderr)

        # keep: b. Generated C: forged in the cache, one dropped from and one added to the
        # signed list. The aggregate is recomputed, so only the files differ.
        mathlib_c = sorted(e['path'] for e in signed['artifacts']['c_files'] if e['path'].startswith('mathlib/'))
        forged_c, dropped_c = mathlib_c[0], mathlib_c[1]
        added_c = 'mathlib/Mathlib/Forged.c'
        c_rel = 'mathlib/.lake/build/ir/' + forged_c.split('/', 1)[1]
        forge(farm, c_rel)
        c_files = [e for e in signed['artifacts']['c_files'] if e['path'] != dropped_c]
        c_files = sorted(c_files + [{'path': added_c, 'sha256': '0' * 64}], key=lambda e: e['path'])
        agg = aggregate((e['path'], e['sha256']) for e in c_files)
        bad_c = dict(signed, generated_c_sha256=agg,
                     artifacts=dict(signed['artifacts'], c_files=c_files, c_aggregate_sha256=agg))
        m, s = sign(key, keys / 'bad-c.json', bad_c)
        stale_dist(repo)
        r = build(repo, work, signers, m, s, farm)
        failed(r, repo, 7, 'artifacts.c_files: REJECTED', forged_c, dropped_c, added_c)
        ok('[6/9]' in r.stdout and 'leanchecker: 76' in r.stdout, 'the Lean build and leanchecker passed first')
        restore(farm, c_rel)
        print('case b (generated C) done', file=sys.stderr)

        # keep: c. Wrong executable hash: everything else is as signed.
        m, s = sign(key, keys / 'bad-exe.json', dict(signed, executable_sha256='0' * 64))
        stale_dist(repo)
        r = build(repo, work, signers, m, s, farm)
        failed(r, repo, 9, 'executable_sha256: REJECTED')
        ok('linked 3134 objects' in r.stdout, 'compiled and linked before the executable check')
        ok(not any(work.iterdir()), 'no build directory left behind')
        for rel in (olean, c_rel):
            ok((farm / rel).samefile(ROOT / '.lake/packages' / rel), f'farm restored: {rel}')
            ok(sha((ROOT / '.lake/packages' / rel).read_bytes()) ==
               (signed['artifacts']['dependency_artifacts'][victim] if rel == olean else
                next(e['sha256'] for e in signed['artifacts']['c_files'] if e['path'] == forged_c)),
               f'the real cache is untouched: {rel}')
    print(f'Passed: {checks} tamper checks.')


if __name__ == '__main__':
    main()
