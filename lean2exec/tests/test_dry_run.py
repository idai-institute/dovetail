#!/usr/bin/env python3
"""Dry run of a release, from start to finish, as docs/RELEASING.md and
docs/VERIFICATION.md describe it, with a test key and a local server.

Runs Lean for about 90 minutes: use the resource limiter. Nothing is published,
pushed or committed outside temporary clones. Keys are generated at test time outside
the repository.

Maintainer:
1. A clone ("maintainer checkout") of HEAD, with the prebuilt dependencies set up as
   the verified build does (immutable outputs hard-linked, the rest copied), minus the
   compiled dependency objects, which the maintainer build compiles itself.
2. The release commit: the release name `v0.0.0-dryrun` is set in Release.lean, the
   source manifest is regenerated, and the change is committed in the clone.
3. `lake build`, then scripts/release.sh, which signs, checks and runs
   verify_release.sh --checkout on its own output.
4. "Publishing": a local HTTP server on the loopback address serves the release files
   as BASE/RELEASE/FILE.

User:
5. Downloads the release files, then runs the verification commands printed in
   docs/RELEASING.md (the text published with the key), extracted from the document.
6. Clones the repository (with the release commit) and plants forged build outputs
   in the clone: a Dovetail .olean, a generated C file and an executable. The verified
   build must ignore them.
7. `lake build verified` online, from the local server. It must succeed. The executable
   in dist/ must have the signed hash, report the release name, and pass the user
   guide's examples.
8. verify_release.sh from the downloaded files, with --checkout --build. It must
   rebuild the same executable.
9. Rollback: the same signed files served as a newer release name are rejected, by
   `lake build verified` (step 2) and by verify_release.sh (check 3).

Usage: python3 tests/test_dry_run.py
"""
import functools
import hashlib
import http.server
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import urllib.request
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parent
NAMESPACE = 'dovetail-auctions-release'
PRINCIPAL = 'maintainer@test'
RELEASE = 'v0.0.0-dryrun'
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1
    print(f'ok: {what.splitlines()[0][:100]}', file=sys.stderr)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(cmd, cwd=None, env=None, check=True):
    r = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise SystemExit(f'failed: {cmd}\n{r.stdout[-3000:]}\n{r.stderr[-3000:]}')
    return r


def published_commands():
    """The verification commands of the text to publish (docs/RELEASING.md)."""
    text = (PACKAGE / 'docs/RELEASING.md').read_text()
    block = re.search(r'```text\nVerify dovetail-auctions <RELEASE>\n(.*?)```', text, re.S).group(1)
    commands, current = [], ''
    for line in block.splitlines():
        s = line.strip()
        if current:
            current += ' ' + s
        elif re.match(r'(ssh-keygen|grep|sha256sum|bash) ', s):
            current = s
        else:
            continue
        if current.endswith('\\'):
            current = current[:-1].rstrip()
        else:
            commands.append(re.sub(r'\s+#.*$', '', current))
            current = ''
    return commands


def verified_build(repo, release, base, work):
    env = {k: v for k, v in os.environ.items() if k in ('HOME', 'USER', 'PATH', 'LANG', 'LEAN_NUM_THREADS')}
    env.update({'DOVETAIL_RELEASE': release, 'DOVETAIL_ALLOWED_SIGNERS': str(SIGNERS),
                'DOVETAIL_PRINCIPAL': PRINCIPAL, 'DOVETAIL_RELEASE_URL': base, 'DOVETAIL_WORK_PARENT': str(work),
                'DOVETAIL_PACKAGES': str(ROOT / '.lake/packages')})
    return subprocess.run(['lake', 'build', 'verified'], cwd=repo / 'lean2exec', env=env, capture_output=True,
                          text=True)


def main():
    global SIGNERS
    if len(sys.argv) != 1:
        raise SystemExit(__doc__)
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(PACKAGE / 'scripts'))
    from build_verified import link_packages

    with tempfile.TemporaryDirectory(prefix='dovetail-dry-run-', dir=PACKAGE / '.lake') as tmp, \
            tempfile.TemporaryDirectory(prefix='dovetail-dry-run-keys-') as outside:
        tmp, outside = Path(tmp), Path(outside)
        key = outside / 'release-key'
        run(['ssh-keygen', '-q', '-t', 'ed25519', '-N', '', '-C', PRINCIPAL, '-f', key])
        kind, blob = Path(str(key) + '.pub').read_text().split()[:2]
        SIGNERS = outside / 'allowed_signers'
        SIGNERS.write_text(f'{PRINCIPAL} namespaces="{NAMESPACE}" {kind} {blob}\n')

        # 1–3. Maintainer.
        maint = tmp / 'maintainer'
        run(['git', 'clone', '-q', '--no-local', ROOT, maint])
        (maint / '.lake').mkdir()
        linked, copied = link_packages(ROOT / '.lake/packages', maint / '.lake/packages')
        print(f'maintainer checkout: {linked} linked, {copied} copied', file=sys.stderr)
        # The copied compiled objects' Lake traces record the original checkout's paths,
        # so the artifact manifest (rightly) cannot tie them to this checkout's C files.
        # A maintainer's own checkout compiles its objects; so does this one (as
        # tests/determinism.sh). They are copies, never links to the real cache.
        objects = [f for f in (maint / '.lake/packages').rglob('*.c.o.export*') if f.is_file()]
        ok(all(f.stat().st_nlink == 1 for f in objects), 'the copied objects are not links into the real cache')
        for f in objects:
            f.unlink()
        rel = maint / 'lean2exec/DovetailAuctions/Release.lean'
        rel.write_text(rel.read_text().replace('def name : String := "unreleased"', f'def name : String := "{RELEASE}"'))
        run([sys.executable, '-B', 'scripts/source_manifest.py', '--write'], cwd=maint)
        run(['git', '-c', 'user.name=Dry Run', '-c', 'user.email=dry-run@test', '-c', 'commit.gpgsign=false',
             'commit', '-q', '-am', f'Release {RELEASE} (dry run)'], cwd=maint)
        run(['lake', 'build'], cwd=maint / 'lean2exec')
        print('maintainer build done', file=sys.stderr)
        published = outside / 'releases'
        r = run([maint / 'lean2exec/scripts/release.sh', RELEASE, key, SIGNERS, PRINCIPAL, published])
        ok(f'RELEASE VERIFIED: {RELEASE}' in r.stdout, 'release.sh verified its own release')
        ok('gh release create' in r.stdout, 'release.sh printed the upload command')
        files = sorted(p.name for p in (published / RELEASE).iterdir())
        ok(len(files) == 16, f'16 release files (14 + SHA256SUMS and its signature): {files}')
        signed = json.loads((published / RELEASE / 'release-manifest.json').read_text())
        commit = run(['git', 'rev-parse', 'HEAD'], cwd=maint).stdout.strip()
        ok(signed['release'] == RELEASE and signed['dovetail_commit'] == commit, 'the manifest names the release commit')

        # 4. Publish on a loopback server.
        class Quiet(http.server.SimpleHTTPRequestHandler):
            def log_message(self, *args):
                pass
        handler = functools.partial(Quiet, directory=str(published))
        server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        base = f'http://127.0.0.1:{server.server_address[1]}'
        try:
            # 5. User: download, then the published commands.
            download = outside / 'download'
            download.mkdir()
            for name in ('SHA256SUMS', 'SHA256SUMS.sig'):
                urllib.request.urlretrieve(f'{base}/{RELEASE}/{name}', download / name)
            for line in (download / 'SHA256SUMS').read_text().splitlines():
                name = line.split('  ', 1)[1]
                urllib.request.urlretrieve(f'{base}/{RELEASE}/{name}', download / name)
            user = tmp / 'user-clone'
            run(['git', 'clone', '-q', '--no-local', maint, user])
            commands = published_commands()
            ok(len(commands) == 5, f'five published commands: {commands}')
            shutil.copy2(SIGNERS, download / 'allowed_signers')
            for c in commands:
                c = (c.replace('<RELEASE>', RELEASE).replace('releases@dovetail', PRINCIPAL)
                     .replace('<clone>', str(user)))
                r = subprocess.run(['bash', '-c', c], cwd=download, capture_output=True, text=True)
                ok(r.returncode == 0, f'published command: {c}\n{r.stdout}\n{r.stderr}')
                if c.startswith("grep '^release '"):
                    ok(r.stdout.strip() == f'release {RELEASE}', f'release-info names the release: {r.stdout}')
            ok(sha(download / 'dovetail-auctions') == signed['executable_sha256'], 'downloaded executable as signed')

            # 6. Forged outputs in the user's clone, which the verified build ignores.
            for f, data in (('.lake/build/lib/lean/Dovetail.olean', b'forged'),
                            ('lean2exec/.lake/build/ir/Main.c', b'int main(void) { return 0; }\n'),
                            ('lean2exec/.lake/build/bin/dovetail-auctions', b'#!/bin/sh\necho forged\n')):
                (user / f).parent.mkdir(parents=True, exist_ok=True)
                (user / f).write_bytes(data)

            # 7. The official verified build, online.
            work = tmp / 'work'
            work.mkdir()
            r = verified_build(user, RELEASE, base, work)
            ok(r.returncode == 0 and 'VERIFIED BUILD SUCCEEDED' in r.stdout,
               f'lake build verified (online):\n{r.stdout[-4000:]}\n{r.stderr[-3000:]}')
            exe = user / 'lean2exec/dist/dovetail-auctions'
            ok(sha(exe) == signed['executable_sha256'], 'dist executable has the signed hash')
            prov = json.loads(run([exe, 'provenance', '--json']).stdout)
            ok(prov['release'] == RELEASE and prov['sha256'] == signed['executable_sha256'],
               f'the executable reports the release: {prov["release"]}')
            r = run([sys.executable, PACKAGE / 'tests/test_user_guide.py', '--binary', exe], check=False)
            ok(r.returncode == 0, f'user guide examples on the released executable:\n{r.stdout}{r.stderr}')
            print('verified build done', file=sys.stderr)

            # 8. Independent rebuild from the downloaded files.
            r = run(['bash', download / 'verify_release.sh', RELEASE, download / 'allowed_signers', PRINCIPAL,
                     download, user, '--checkout', '--build', work, ROOT / '.lake/packages'], check=False)
            ok(r.returncode == 0 and 'RELEASE VERIFIED' in r.stdout, f'verify_release.sh --build:\n{r.stdout[-4000:]}\n'
               f'{r.stderr[-3000:]}')
            ok(sha(work / 'dovetail-auctions') == signed['executable_sha256'], 'independent rebuild has the signed hash')

            # 9. Rollback: the dry-run files served as a newer release.
            shutil.copytree(published / RELEASE, published / 'v0.0.1')
            r = verified_build(user, 'v0.0.1', base, work)
            ok(r.returncode == 1 and 'VERIFIED BUILD FAILED at step 2' in r.stdout + r.stderr
               and "not the expected 'v0.0.1'" in r.stdout + r.stderr, f'rollback rejected:\n{r.stdout}\n{r.stderr}')
            ok(not (user / 'lean2exec/dist').exists(), 'dist/ removed after the rejected rollback')
            r = run(['bash', download / 'verify_release.sh', 'v0.0.1', download / 'allowed_signers', PRINCIPAL,
                     download, user], check=False)
            ok(r.returncode == 1 and f"the signed release is '{RELEASE}', not the expected 'v0.0.1'" in r.stderr,
               f'verify_release.sh rollback rejected:\n{r.stderr}')
            ok(not any(p.name.startswith(('verified-', 'verify-release.')) for p in work.iterdir()),
               'no build directory left behind')
        finally:
            server.shutdown()
    print(f'Passed: {checks} dry-run checks.')


if __name__ == '__main__':
    main()
