#!/usr/bin/env python3
"""Release manifest of dovetail-auctions (maintainer side, unsigned).

The release manifest is the document the maintainer signs. It authenticates both
the inputs and the outputs of the build:
- the sources: every file of the Dovetail commit, as `git archive` extracts it,
  with its SHA-256 (`source_files`), so the Lean implementation, the proofs, the
  build scripts, the lakefiles, the lock files, the verifier and the executable's
  entry point are all covered;
- the pinned configuration: the toolchain, the lock files and the build
  configuration, also summarized in separate digests;
- the outputs: the artifact manifest of `c_manifest.py` (`artifacts`): every
  generated C file, the compile and link commands, the toolchain libraries, the
  prebuilt dependency artifacts and the executable's SHA-256.

Aggregate digests use one encoding throughout: SHA-256 over the lines
`path NUL sha256 LF`, sorted by path. The output is deterministic (sorted keys, no
timestamps, no absolute paths).

Preconditions (checked): the working tree is clean (no tracked change and no
untracked file), so the build is of the commit `HEAD`; `lake build` in lean2exec/
succeeds (this script runs it, and it is a no-op if the build is current); the
executable reports the release name given here (`DovetailAuctions/Release.lean`).
The release name `unreleased` is refused unless --allow-unreleased is given (tests).

Usage (runs Lean: use the resource limiter on shared hosts):
    python3 lean2exec/scripts/release_manifest.py --release NAME --out FILE [--allow-unreleased]

Signing is separate (`scripts/release.sh`); authentication is
`scripts/authenticate_manifest.py`.
"""
import argparse
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import c_manifest  # noqa: E402

TOOL_VERSION = 'release_manifest 1'
SCHEMA_VERSION = 1
PACKAGE = c_manifest.PACKAGE
ROOT = c_manifest.ROOT
RELEASE_NAME = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$')
LOCK_FILES = ['lake-manifest.json', 'lean2exec/lake-manifest.json']
BUILD_CONFIGURATION = ['lean-toolchain', 'lakefile.lean', 'lean2exec/lean-toolchain',
                       'lean2exec/lakefile.lean']


class ReleaseError(Exception):
    pass


def git(*args, binary=False):
    out = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, check=True).stdout
    return out if binary else out.decode()


def aggregate(digests):
    """SHA-256 over `path NUL sha256 LF` lines sorted by path (as c_aggregate_sha256)."""
    return hashlib.sha256(''.join(f'{p}\0{h}\n' for p, h in sorted(digests.items())).encode()).hexdigest()


def valid_release(name):
    return bool(RELEASE_NAME.match(name)) and name != 'latest' and '..' not in name


def source_files(commit):
    """Every file of the commit, hashed from the `git archive` stream (no extraction)."""
    files, executables = {}, []
    with tarfile.open(fileobj=io.BytesIO(git('archive', '--format=tar', commit, binary=True))) as tar:
        for member in tar:
            if member.isdir() or member.name == 'pax_global_header':
                continue
            if not member.isfile():
                raise ReleaseError(f'not a regular file in the commit: {member.name}')
            files[member.name] = hashlib.sha256(tar.extractfile(member).read()).hexdigest()
            if member.mode & 0o111:
                executables.append(member.name)
    tracked = set(filter(None, git('ls-tree', '-r', '--name-only', '-z', commit).split('\0')))
    if tracked != set(files):
        raise ReleaseError('git archive and git ls-tree list different files: '
                           f'{sorted(tracked ^ set(files))[:10]}')
    return files, sorted(executables)


def build_release_manifest(release, allow_unreleased=False):
    if not valid_release(release):
        raise ReleaseError(f'invalid release name: {release!r} (letters, digits, ".", "_", "-"; not "latest")')
    if release == 'unreleased' and not allow_unreleased:
        raise ReleaseError('the release name "unreleased" is for tests only (--allow-unreleased)')
    dirty = git('status', '--porcelain', '--untracked-files=all')
    if dirty:
        raise ReleaseError('the working tree is not clean; commit or remove:\n' + dirty[:2000])
    commit = git('rev-parse', '--verify', 'HEAD^{commit}').strip()

    subprocess.run(['lake', 'build'], cwd=PACKAGE, check=True, stdout=subprocess.DEVNULL)
    exe = c_manifest.BIN / c_manifest.EXE
    provenance = json.loads(subprocess.check_output([str(exe), 'provenance', '--json'], text=True))
    if provenance['release'] != release:
        raise ReleaseError(f'the executable reports release {provenance["release"]!r}, not {release!r}: '
                           'set DovetailAuctions/Release.lean in the release commit')

    artifacts = c_manifest.build_manifest()
    files, executables = source_files(commit)
    if git('status', '--porcelain', '--untracked-files=all'):
        raise ReleaseError('the working tree changed while the manifest was built')
    if files['lean-toolchain'] != files['lean2exec/lean-toolchain']:
        raise ReleaseError('lean-toolchain and lean2exec/lean-toolchain differ')
    for f in c_manifest.CONFIG_FILES:
        if artifacts['config_files'][f] != files[f]:
            raise ReleaseError(f'{f}: the build used a different file than the commit')

    return {
        'schema_version': SCHEMA_VERSION,
        'release': release,
        'release_tool_version': TOOL_VERSION,
        'dovetail_commit': commit,
        'toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'lean_githash': artifacts['lean_githash'],
        'entry_point': {'executable': c_manifest.EXE, 'lakefile': 'lean2exec/lakefile.lean',
                        'root_module': c_manifest.ROOT_MODULE, 'root_file': 'lean2exec/Main.lean'},
        'source_files': [{'path': p, 'sha256': files[p]} for p in sorted(files)],
        'executable_source_files': executables,
        'lean_source_sha256': aggregate(files),
        'dependency_lock_sha256': aggregate({f: files[f] for f in LOCK_FILES}),
        'build_configuration_sha256': aggregate({f: files[f] for f in BUILD_CONFIGURATION}),
        'generated_c_sha256': artifacts['c_aggregate_sha256'],
        'executable_sha256': artifacts['executable_sha256'],
        'artifacts': artifacts,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--release', required=True)
    parser.add_argument('--out', required=True, help='output file (must not exist)')
    parser.add_argument('--allow-unreleased', action='store_true', help='accept the name "unreleased" (tests)')
    args = parser.parse_args()
    out = Path(args.out)
    if out.exists():
        parser.error(f'--out already exists: {out}')
    try:
        manifest = build_release_manifest(args.release, args.allow_unreleased)
    except (ReleaseError, c_manifest.ManifestError, subprocess.CalledProcessError, OSError, KeyError) as e:
        print(f'release_manifest: error: {e}', file=sys.stderr)
        sys.exit(1)
    out.write_text(json.dumps(manifest, indent=1, sort_keys=True) + '\n')
    print(f'release {manifest["release"]} at {manifest["dovetail_commit"]}: '
          f'{len(manifest["source_files"])} source files, '
          f'{len(manifest["artifacts"]["c_files"])} C files, executable {manifest["executable_sha256"]}',
          file=sys.stderr)


if __name__ == '__main__':
    main()
