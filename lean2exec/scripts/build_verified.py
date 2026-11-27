#!/usr/bin/env python3
"""The official verified build of dovetail-auctions (`lake build verified`).

It builds the executable from a fresh copy of the signed commit and accepts it only
if every input and output matches an authenticated release manifest. It stops at
the first failure, and then lean2exec/dist/ holds no executable.

 1. Remove lean2exec/dist/, so that a failed build never leaves an executable there.
 2. Authenticate the release manifest (scripts/authenticate_manifest.py: the
    user's allowed_signers file, online or offline, ssh-keygen -Y verify, release
    pin).
 3. Pin the toolchain: resolve the manifest's toolchain through elan, check its
    `lean --githash` against the manifest, and from then on run only that
    toolchain's binaries, by absolute path, in a cleared environment (no LEAN_PATH,
    LEAN_CC, CC, LEAN_SYSROOT, ELAN_TOOLCHAIN, ...).
 4. Extract the signed commit with `git archive` into a new private directory and
    check every file against `source_files`, in both directions (and the executable
    bits). Nothing from the working tree is used: no untracked file, no edited
    file, no stale build output.
    From here on, the build continues with the copy of this script in the checked
    tree, so the remaining steps run authenticated code.
 5. Set up the prebuilt dependencies (Mathlib and the others) in the fresh tree and
    check every prebuilt artifact the executable imports against
    `dependency_artifacts`. They are authenticated by hash, not rebuilt.
    The build outputs Lake never rewrites (`.olean`, `.olean.server`,
    `.olean.private`, `.ilean`, `.c`) are hard-linked, everything else (Lake's
    trace and hash files, the package checkouts) is copied. Hard links keep the
    build inside the 2 GiB budget of shared hosts: copies would be new files whose
    pages, read again and again by Lean and leanchecker, must all be charged to the
    build's own memory budget, which made leanchecker disk-bound (49 minutes
    instead of 9). The cost: the linked files are the dependency cache's own
    files. They are checked before the build and again after it (step 6), so a
    change made during the build is detected, but this script cannot prevent
    another process running as you from changing them meanwhile.
 6. Build Dovetail and lean2exec from source in the fresh tree. This kernel-checks
    every proof, and runs `AuditGuarantees` and `leanchecker` (which replays the
    declarations of every Dovetail and lean2exec module in the executable's import
    closure through the kernel again: 76 modules, about 9 minutes). The prebuilt dependencies are checked again
    with the proved comparator (`verify-artifacts`, built here from the checked
    sources), and so are the sources.
 7. Compute the import closure (scripts/closure.lean), copy every C file it needs
    into a private staging directory, make the copies read-only, and check them
    against `c_files` with `verify-artifacts`: a missing, extra or changed file
    fails.
 8. Check the toolchain libraries against `toolchain_libs`, compile the staged
    copies (and only them) with the manifest's compile command and the pinned
    clang, and link with the manifest's link command. The linker's input trace must
    be exactly the compiled objects and the authenticated toolchain libraries.
 9. Check the executable against `executable_sha256` and publish it atomically to
    lean2exec/dist/dovetail-auctions, with the authenticated manifest.

Configuration (environment variables, because `lake build verified` takes no
arguments):
  DOVETAIL_RELEASE          the release to build (required), e.g. v0.1.0
  DOVETAIL_ALLOWED_SIGNERS  your OpenSSH allowed_signers file, outside the repository (required)
  DOVETAIL_PRINCIPAL        the signer identity in that file (required)
  DOVETAIL_MANIFEST, DOVETAIL_SIGNATURE
                            offline mode: the downloaded release-manifest.json and .sig
  DOVETAIL_RELEASE_URL      online mode (when DOVETAIL_MANIFEST is unset): the base URL,
                            default the repository's GitHub release assets
  DOVETAIL_PACKAGES         the prebuilt dependency checkout to copy (default: the
                            repository's .lake/packages, filled by `lake exe cache get`)
  DOVETAIL_WORK_PARENT      where the private build directory is created (default
                            lean2exec/.lake; about 1 GB, removed at the end). It must be on
                            the same file system as DOVETAIL_PACKAGES (hard links, step 5)
  DOVETAIL_JOBS             parallel C compilations (default 1: under the 2 GiB limit of
                            shared hosts, parallel clang processes could run out of memory)
  DOVETAIL_KEEP_WORK=1      keep the build directory (tests, debugging)
  DOVETAIL_LEAN_PREFIX      use this toolchain directory instead of resolving it with
                            elan (its githash is still checked)

Exit status: 0 verified and published; 1 a check failed; 2 configuration error.

Trust limits: this script and the lakefile that calls it come from the repository
you run it in. If an attacker changed them, this command proves nothing; the
independent verification workflow (docs/VERIFICATION.md, step 10) does not rely on
them. Run it under the resource limiter on shared hosts: it builds Lean.
"""
import argparse
import hashlib
import io
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
PACKAGE = SCRIPTS.parent
ROOT = PACKAGE.parent
EXE = 'dovetail-auctions'
STEPS = {
    1: 'remove the previous verified output',
    2: 'authenticate the release manifest',
    3: 'pin the toolchain',
    4: 'extract and check the sources',
    5: 'copy and check the prebuilt dependencies',
    6: 'build and check the Lean code',
    7: 'stage and check the generated C',
    8: 'compile and link the checked C',
    9: 'check and publish the executable',
}
KEPT_ENV = ('HOME', 'USER', 'LOGNAME', 'LANG', 'LC_ALL', 'TERM', 'LEAN_NUM_THREADS')


class Failure(Exception):
    pass


class ConfigError(Exception):
    pass


step_started = [0.0]


def step(n):
    step_started[0] = time.time()
    print(f'[{n}/9] {STEPS[n]}', flush=True)
    return n


def info(msg):
    print(f'      {msg}', flush=True)


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def run(cmd, *, env, cwd=None, log=None, input=None, what=None):
    """Runs a command; on failure raises Failure with the end of its output."""
    if log:
        with open(log, 'ab') as f:
            f.write(f'$ {" ".join(map(str, cmd))}\n'.encode())
            result = subprocess.run(list(map(str, cmd)), cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT,
                                    input=input)
        if result.returncode != 0:
            tail = Path(log).read_bytes()[-3000:].decode(errors='replace')
            raise Failure(f'{what or cmd[0]} failed (exit {result.returncode}); end of {log}:\n{tail}')
        return result
    result = subprocess.run(list(map(str, cmd)), cwd=cwd, env=env, capture_output=True, input=input)
    if result.returncode != 0:
        out = (result.stdout + result.stderr).decode(errors='replace')[-3000:]
        raise Failure(f'{what or cmd[0]} failed (exit {result.returncode}):\n{out}')
    return result


def clean_env(prefix, work):
    env = {k: os.environ[k] for k in KEPT_ENV if k in os.environ}
    env['PATH'] = f'{prefix}/bin:/usr/bin:/bin'
    env['TMPDIR'] = str(work / 'tmp')
    return env


def load_manifest(work):
    return json.loads((work / 'release-manifest.json').read_text())


def field(manifest, *keys):
    value = manifest
    for k in keys:
        if not isinstance(value, dict) or k not in value:
            raise Failure(f'the authenticated manifest has no field {".".join(keys)}')
        value = value[k]
    return value


def verify(work, env, *args, stdin=None):
    """The proved comparator, built in step 6 from the checked sources."""
    tool = work / 'src/lean2exec/.lake/build/bin/verify-artifacts'
    result = subprocess.run([str(tool), *map(str, args)], env=env, input=stdin, capture_output=True, text=True)
    out = (result.stdout + result.stderr).strip()
    if result.returncode != 0:
        raise Failure(f'verify-artifacts {args[0]} {args[2]}: {out[-3000:]}')
    info(f'{args[2]}: {out.splitlines()[-1] if out else "accepted"}')


def sums_lines(pairs):
    """`sha256sum` output lines for (displayed path, file) pairs, computed by sha256sum itself."""
    lines = []
    files = [f for _, f in pairs]
    for i in range(0, len(files), 500):
        out = subprocess.run(['sha256sum', '--', *map(str, files[i:i + 500])], capture_output=True, text=True,
                             check=True).stdout.splitlines()
        lines += out
    if len(lines) != len(pairs):
        raise Failure('sha256sum printed an unexpected number of lines')
    result = []
    for (shown, f), line in zip(pairs, lines):
        digest, name = line[:64], line[66:]
        if name != str(f) or '\\' in line[:1]:
            raise Failure(f'unexpected sha256sum output for {f}')
        result.append(f'{digest}  {shown}\n')
    return ''.join(result)


# ---------------------------------------------------------------- stage 1

def resolve_prefix(toolchain):
    override = os.environ.get('DOVETAIL_LEAN_PREFIX')
    if override:
        return Path(override).resolve()
    elan = shutil.which('elan') or str(Path.home() / '.elan/bin/elan')
    proxy = Path(elan).resolve().parent / 'lean'
    if not Path(elan).exists() or not proxy.exists():
        raise ConfigError('elan was not found; install elan or set DOVETAIL_LEAN_PREFIX')
    if not re.fullmatch(r'[A-Za-z0-9._/:-]+', toolchain):
        raise Failure(f'unexpected toolchain name in the manifest: {toolchain!r}')
    out = subprocess.run([str(proxy), f'+{toolchain}', '--print-prefix'], capture_output=True, text=True,
                         env={'PATH': '/usr/bin:/bin', 'HOME': os.environ.get('HOME', '')})
    if out.returncode != 0:
        raise Failure(f'cannot resolve the toolchain {toolchain} with elan: {out.stderr.strip()}')
    return Path(out.stdout.strip()).resolve()


def check_githash(prefix, manifest):
    lean = prefix / 'bin/lean'
    if not lean.is_file():
        raise Failure(f'no lean binary in the toolchain directory {prefix}')
    githash = subprocess.run([str(lean), '--githash'], capture_output=True, text=True,
                             env={'PATH': '/usr/bin:/bin'}).stdout.strip()
    expected = field(manifest, 'lean_githash')
    if githash != expected:
        raise Failure(f'{lean} --githash is {githash!r}; the manifest requires {expected!r}')
    return githash


def check_sources(src, manifest):
    expected = {e['path']: e['sha256'] for e in field(manifest, 'source_files')}
    expected_exec = set(field(manifest, 'executable_source_files'))
    actual, actual_exec = {}, set()
    for p in sorted(src.rglob('*')):
        if p.is_symlink() or not (p.is_file() or p.is_dir()):
            raise Failure(f'not a regular file in the extracted commit: {p.relative_to(src)}')
        if p.is_file():
            rel = p.relative_to(src).as_posix()
            actual[rel] = sha256(p)
            if p.stat().st_mode & 0o111:
                actual_exec.add(rel)
    problems = [f'missing from the commit: {p}' for p in sorted(set(expected) - set(actual))]
    problems += [f'not in the manifest: {p}' for p in sorted(set(actual) - set(expected))]
    problems += [f'different: {p}' for p in sorted(set(actual) & set(expected)) if actual[p] != expected[p]]
    problems += [f'executable bit differs: {p}' for p in sorted(actual_exec ^ expected_exec)]
    if problems:
        raise Failure(f'{len(problems)} source problems:\n  ' + '\n  '.join(problems[:30]))
    return len(actual)


def stage1(args):
    origin = ROOT
    dist = PACKAGE / 'dist'
    n = step(1)
    try:
        for stale in [dist, *PACKAGE.glob('.dist.tmp-*')]:
            if stale.is_symlink() or stale.is_file():
                stale.unlink()
            elif stale.exists():
                shutil.rmtree(stale)
        info(f'{dist}: absent')

        release = os.environ.get('DOVETAIL_RELEASE')
        signers = os.environ.get('DOVETAIL_ALLOWED_SIGNERS')
        principal = os.environ.get('DOVETAIL_PRINCIPAL')
        if not (release and signers and principal):
            raise ConfigError('set DOVETAIL_RELEASE, DOVETAIL_ALLOWED_SIGNERS and DOVETAIL_PRINCIPAL '
                              '(see the header of scripts/build_verified.py)')
        manifest_file, signature = os.environ.get('DOVETAIL_MANIFEST'), os.environ.get('DOVETAIL_SIGNATURE')
        if bool(manifest_file) != bool(signature):
            raise ConfigError('offline mode needs both DOVETAIL_MANIFEST and DOVETAIL_SIGNATURE')
        try:
            jobs = max(1, int(os.environ.get('DOVETAIL_JOBS') or 1))
        except ValueError:
            raise ConfigError('DOVETAIL_JOBS must be a number')
        config = {'origin': str(origin), 'jobs': jobs, 'keep': os.environ.get('DOVETAIL_KEEP_WORK') == '1',
                  'packages': str(Path(os.environ.get('DOVETAIL_PACKAGES') or origin / '.lake/packages').resolve())}
        parent = Path(os.environ.get('DOVETAIL_WORK_PARENT') or PACKAGE / '.lake')
        parent.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(prefix='verified-', dir=parent)).resolve()
        os.chmod(work, 0o700)
        (work / 'tmp').mkdir()
        info(f'private build directory: {work}')
    except OSError as e:
        raise Failure(str(e)) from e
    try:
        n = step(2)
        mode = (['--offline', manifest_file, signature] if manifest_file else
                ['--online', '--base-url', os.environ.get('DOVETAIL_RELEASE_URL') or
                 'https://github.com/idai-institute/dovetail/releases/download'])
        auth = subprocess.run([sys.executable, '-I', str(SCRIPTS / 'authenticate_manifest.py'), '--release', release,
                               '--allowed-signers', signers, '--principal', principal, *mode,
                               '--out', str(work / 'release-manifest.json')], capture_output=True, text=True)
        if auth.returncode != 0:
            raise Failure((auth.stdout + auth.stderr).strip())
        info(auth.stdout.strip())
        manifest = load_manifest(work)

        n = step(3)
        prefix = resolve_prefix(field(manifest, 'toolchain'))
        githash = check_githash(prefix, manifest)
        info(f'{prefix} (lean --githash {githash})')

        n = step(4)
        commit = field(manifest, 'dovetail_commit')
        if not re.fullmatch(r'[0-9a-f]{40}', commit):
            raise Failure(f'invalid dovetail_commit in the manifest: {commit!r}')
        git = [shutil.which('git', path='/usr/bin:/bin') or 'git', '-C', str(origin)]
        if subprocess.run([*git, 'cat-file', '-e', f'{commit}^{{commit}}'], capture_output=True).returncode != 0:
            raise Failure(f'commit {commit} is not in this repository; fetch it first (git fetch origin)')
        src = work / 'src'
        src.mkdir()
        archive = subprocess.run([*git, 'archive', '--format=tar', commit], capture_output=True)
        if archive.returncode != 0:
            raise Failure(f'git archive failed: {archive.stderr.decode(errors="replace")}')
        with tarfile.open(fileobj=io.BytesIO(archive.stdout)) as tar:
            tar.extractall(src, filter='data')
        count = check_sources(src, manifest)
        if (src / 'lean-toolchain').read_text().strip() != field(manifest, 'toolchain'):
            raise Failure('lean-toolchain in the commit differs from the manifest toolchain')
        info(f'commit {commit}: {count} files, all as signed')
        (work / 'state.json').write_text(json.dumps(config | {'prefix': str(prefix)}))
    except Failure as e:
        raise Failure(f'step {n} ({STEPS[n]}): {e}', work) from e
    except ConfigError as e:
        raise ConfigError(str(e), work) from e
    # Continue with the authenticated copy of this script.
    checked = work / 'src/lean2exec/scripts/build_verified.py'
    # -B: no __pycache__ in the checked tree (step 6 rechecks that it is unchanged).
    os.execve(sys.executable, [sys.executable, '-I', '-B', str(checked), '--continue', str(work)], dict(os.environ))


# ---------------------------------------------------------------- stage 2

def closure_objects(src_pkg, env, prefix, work):
    """Import closure of Main in the fresh tree, classified as by c_manifest.py:
    {object: (logical C path, C path, package, module, .olean path)}."""
    sys.dont_write_bytecode = True     # nothing may be written into the checked tree
    sys.path.insert(0, str(SCRIPTS))
    import c_manifest
    saved = work / 'closure.tsv'
    saved.write_bytes(run(['lake', 'env', 'lean', '--run', 'scripts/closure.lean', 'Main'], env=env,
                          cwd=src_pkg, what='closure.lean').stdout)
    objects, _ = c_manifest.classify(c_manifest.closure(str(saved)), prefix)
    return objects


LINKED_SUFFIXES = ('.olean', '.olean.server', '.olean.private', '.ilean', '.c')


def link_packages(source, target):
    """Recreates the dependency checkout: build outputs that Lake never rewrites are
    hard-linked (same file, no new page cache); every other file is copied with its
    metadata, so that Lake's own trace files are private to this build."""
    linked = copied = 0
    if os.stat(source).st_dev != os.stat(target.parent).st_dev:
        raise Failure(f'{source} and the build directory are on different file systems, so the prebuilt '
                      'outputs cannot be hard-linked: set DOVETAIL_WORK_PARENT to a directory on the same one')
    for d, dirs, files in os.walk(source):
        rel = Path(d).relative_to(source)
        out = target / rel
        out.mkdir(parents=True, exist_ok=True)
        in_build = '.lake' in rel.parts and 'build' in rel.parts
        for name in dirs:
            if (Path(d) / name).is_symlink():
                os.symlink(os.readlink(Path(d) / name), out / name)
        dirs[:] = [x for x in dirs if not (Path(d) / x).is_symlink()]
        for name in files:
            f = Path(d) / name
            if f.is_symlink():
                os.symlink(os.readlink(f), out / name)
            elif in_build and name.endswith(LINKED_SUFFIXES):
                os.link(f, out / name)
                linked += 1
            else:
                shutil.copy2(f, out / name)
                copied += 1
    return linked, copied


def stage2(work):
    state = json.loads((work / 'state.json').read_text())
    origin, prefix = Path(state['origin']), Path(state['prefix'])
    manifest = load_manifest(work)
    check_githash(prefix, manifest)
    env = clean_env(prefix, work)
    os.environ.clear()
    os.environ.update(env)
    src = work / 'src'
    src_pkg = src / 'lean2exec'
    logs = work / 'logs'
    logs.mkdir()
    n = 5
    try:
        n = step(5)
        packages = Path(state['packages'])
        if not packages.is_dir():
            raise Failure(f'no prebuilt dependencies at {packages}: run `lake exe cache get` in the repository')
        (src / '.lake').mkdir()
        linked, copied = link_packages(packages, src / '.lake/packages')
        info(f'{linked} prebuilt outputs hard-linked, {copied} other files copied from {packages}')
        deps = field(manifest, 'artifacts', 'dependency_artifacts')
        bad = []
        for logical, digest in sorted(deps.items()):
            package, rel = logical.split('/', 1)
            f = src / '.lake/packages' / package / '.lake/build/lib/lean' / rel
            if not f.is_file():
                bad.append(f'missing: {logical}')
            elif sha256(f) != digest:
                bad.append(f'different: {logical}')
        if bad:
            raise Failure(f'{len(bad)} prebuilt dependency artifacts do not match:\n  ' + '\n  '.join(bad[:30]))
        info(f'{len(deps)} prebuilt artifacts (.olean, .olean.server, .olean.private) as signed')

        n = step(6)
        run(['lake', 'build', 'DovetailAuctions', 'AuditGuarantees', 'verify-artifacts'], env=env, cwd=src_pkg,
            log=logs / 'lake-build.log', what='lake build')
        audit_re = re.compile(r'(Guarantee audit|Compiled-code audit|Whole program|Artifact verifier|'
                              r'Theorem-to-code|Executed definitions|Core origin|Executable root).*')
        audit = [m.group(0) for l in (logs / 'lake-build.log').read_text(errors='replace').splitlines()
                 if (m := audit_re.search(l))]
        for line in audit:
            info(line)
        if len(audit) < 8:
            raise Failure('the AuditGuarantees report is missing from the build log')
        objects = closure_objects(src_pkg, env, prefix, work)
        ours = sorted({name for (_, _, package, name, _) in objects.values()
                       if package in ('dovetail', 'dovetailAuctions')})
        run(['lake', 'env', 'leanchecker', *ours], env=env, cwd=src_pkg, log=logs / 'leanchecker.log',
            what='leanchecker')
        info(f'leanchecker: {len(ours)} Dovetail and lean2exec modules replayed through the kernel')
        # The proved comparator, now built from the checked sources, rechecks the
        # sources (the build must not have changed them) and the dependency artifacts
        # the executable imports (exactly the signed set).
        source_pairs = sorted((p.relative_to(src).as_posix(), p) for p in src.rglob('*')
                              if p.is_file() and '.lake' not in p.relative_to(src).parts)
        verify(work, env, 'files', work / 'release-manifest.json', 'source_files', '-', stdin=sums_lines(source_pairs))
        dep_pairs = []
        for logical, c_path, package, name, olean in objects.values():
            if package in ('dovetail', 'dovetailAuctions'):
                continue
            rel = Path(*name.split('.')).with_suffix('.olean').as_posix()
            for suffix in ('', '.server', '.private'):
                f = Path(str(olean) + suffix)
                if f.exists():
                    dep_pairs.append((f'{package}/{rel}{suffix}', f))
        verify(work, env, 'files', work / 'release-manifest.json', 'artifacts.dependency_artifacts', '-',
               stdin=sums_lines(sorted(dep_pairs)))
        verify(work, env, 'value', work / 'release-manifest.json', 'lean_githash',
               run([prefix / 'bin/lean', '--githash'], env=env).stdout.decode().strip())

        n = step(7)
        stage = work / 'stage'
        staged = {}
        for logical, c_path, package, name, olean in objects.values():
            target = stage / logical
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(c_path, target)
            os.chmod(target, 0o444)
            staged[logical] = target
        for d in sorted({p.parent for p in staged.values()}, key=lambda p: -len(p.parts)):
            os.chmod(d, 0o555)
        verify(work, env, 'files', work / 'release-manifest.json', 'artifacts.c_files', '-',
               stdin=sums_lines(sorted(staged.items())))

        n = step(8)
        libs = field(manifest, 'artifacts', 'toolchain_libs')
        lib_pairs = []
        for key in sorted(libs):
            if not key.startswith('$LEAN_PREFIX/') or '..' in key.split('/'):
                raise Failure(f'unexpected toolchain library path in the manifest: {key}')
            lib_pairs.append((key, prefix / key[len('$LEAN_PREFIX/'):]))
        verify(work, env, 'files', work / 'release-manifest.json', 'artifacts.toolchain_libs', '-',
               stdin=sums_lines(lib_pairs))
        compile_cmd = field(manifest, 'artifacts', 'compile_command')
        link_cmd = field(manifest, 'artifacts', 'link_command')
        for cmd in (compile_cmd, link_cmd):
            if cmd[0] != '$LEAN_PREFIX/bin/clang':
                raise Failure(f'the manifest command does not use the pinned clang: {cmd[0]}')
        if compile_cmd.count('$SRC') != 1 or compile_cmd.count('$OUT') != 1:
            raise Failure('the manifest compile command must name $SRC and $OUT once')
        obj_dir = work / 'obj'

        def compile_one(item):
            logical, source = item
            out = obj_dir / (logical + '.o')
            out.parent.mkdir(parents=True, exist_ok=True)
            cmd = [str(source) if a == '$SRC' else str(out) if a == '$OUT' else a.replace('$LEAN_PREFIX', str(prefix))
                   for a in compile_cmd]
            result = subprocess.run(cmd, env=env, capture_output=True)
            if result.returncode != 0:
                raise Failure(f'compiling {logical} failed:\n{result.stderr.decode(errors="replace")[-2000:]}')
            return logical

        jobs = state['jobs']
        done = 0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for _ in pool.map(compile_one, sorted(staged.items())):
                done += 1
                if done % 500 == 0 or done == len(staged):
                    info(f'compiled {done}/{len(staged)} ({int(time.time() - step_started[0])} s)')
        order = field(manifest, 'artifacts', 'link_order')
        if sorted(order) != sorted(staged):
            raise Failure('the manifest link order does not list exactly the checked C files')
        objects_in_order = [obj_dir / (logical + '.o') for logical in order]
        rsp = work / 'link.rsp'
        link_args = [a.replace('$LEAN_PREFIX', str(prefix)) for a in field(manifest, 'artifacts', 'link_args')]
        rsp.write_text(' '.join(json.dumps(str(a)) if re.search(r'[\s"\'\\]', str(a)) else str(a)
                                for a in [*objects_in_order, *link_args]) + '\n')
        out_dir = work / 'out'
        out_dir.mkdir()
        exe = out_dir / EXE
        cmd = [str(exe) if a == '$OUT' else '@' + str(rsp) if a == '@$RSP' else a.replace('$LEAN_PREFIX', str(prefix))
               for a in link_cmd]
        trace = run([*cmd, '-Wl,--trace'], env=env, what='link').stdout.decode().splitlines()
        read = set()
        for line in trace:
            line = line.strip()
            if line:
                read.add(re.match(r'^(.*?)(\(.*\))?$', line).group(1))
        objs = {str(o) for o in objects_in_order}
        missing_objs = objs - read
        others = {str(Path(p).resolve()) for p in read - objs}
        allowed = {str(path.resolve()) for _, path in lib_pairs}
        if missing_objs or others != allowed:
            raise Failure('the linker inputs differ from the checked objects and toolchain libraries:\n'
                          f'  objects not read: {sorted(missing_objs)[:5]}\n'
                          f'  unexpected inputs: {sorted(others - allowed)[:10]}\n'
                          f'  authenticated libraries not read: {sorted(allowed - others)[:10]}')
        info(f'linked {len(objs)} objects and {len(allowed)} authenticated toolchain libraries')

        n = step(9)
        digest = sha256(exe)
        verify(work, env, 'value', work / 'release-manifest.json', 'executable_sha256', digest)
        tmp = Path(tempfile.mkdtemp(prefix='.dist.tmp-', dir=origin / 'lean2exec'))
        shutil.copyfile(exe, tmp / EXE)
        os.chmod(tmp / EXE, 0o755)
        shutil.copyfile(work / 'release-manifest.json', tmp / 'release-manifest.json')
        if sha256(tmp / EXE) != digest:
            raise Failure('the copy in dist/ differs from the checked executable')
        os.chmod(tmp, 0o755)
        os.rename(tmp, origin / 'lean2exec/dist')
    except Failure as e:
        raise Failure(f'step {n} ({STEPS[n]}): {e}', work) from e
    except (OSError, subprocess.CalledProcessError, KeyError, ValueError) as e:
        raise Failure(f'step {n} ({STEPS[n]}): {type(e).__name__}: {e}', work) from e
    print(f'VERIFIED BUILD SUCCEEDED: release {manifest["release"]}, commit {manifest["dovetail_commit"]}\n'
          f'  executable: {origin / "lean2exec/dist" / EXE}\n  sha256:     {digest}')
    return work


def keep_work(work):
    try:
        return json.loads((work / 'state.json').read_text()).get('keep', False)
    except (OSError, ValueError):
        return os.environ.get('DOVETAIL_KEEP_WORK') == '1'


def cleanup(work):
    if work is None or keep_work(work):
        if work is not None:
            print(f'kept the build directory: {work}')
        return
    for d, dirs, _ in os.walk(work):         # staged files and directories are read-only
        for x in dirs:
            p = Path(d) / x
            if not p.is_symlink():
                os.chmod(p, stat.S_IRWXU)
    shutil.rmtree(work, ignore_errors=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--continue', dest='work', help=argparse.SUPPRESS)
    args = parser.parse_args()
    work = None
    try:
        if args.work:
            work = Path(args.work)
            stage2(work)
        else:
            stage1(args)               # replaces this process with stage 2
    except ConfigError as e:
        work = e.args[1] if len(e.args) > 1 else work
        print(f'VERIFIED BUILD NOT STARTED: {e.args[0]}', file=sys.stderr)
        cleanup(work)
        sys.exit(2)
    except Failure as e:
        work = e.args[1] if len(e.args) > 1 else work
        print(f'VERIFIED BUILD FAILED at {e.args[0]}\nlean2exec/dist/ holds no executable.', file=sys.stderr)
        cleanup(work)
        sys.exit(1)
    cleanup(work)


if __name__ == '__main__':
    main()
