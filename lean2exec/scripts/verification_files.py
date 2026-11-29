#!/usr/bin/env python3
"""Plain-text verification files of a release (maintainer side).

The independent verification workflow (docs/VERIFICATION.md, verify_release.sh)
uses only git, sha256sum, ssh-keygen and coreutils: no JSON parser and no code from
the repository. So that it does not have to parse the release manifest, this script
writes the manifest's lists as plain text files, in `sha256sum` format where
possible. release.sh then lists every release asset in SHA256SUMS and signs that
file, so the text files are authenticated exactly like the manifest.

Files written to OUTDIR (an existing directory; none of them may exist yet):
  release-info.txt        `key value` lines: release, commit, toolchain, lean_githash,
                          executable_sha256, lean_source_sha256, generated_c_sha256,
                          release_manifest_sha256 (binds these files to the JSON manifest)
  sources.sha256          every file of the commit, paths from the repository root
  executable-files.txt    the files of the commit with an executable bit
  dependencies.sha256     the imported prebuilt artifacts, paths from the repository root
                          (.lake/packages/<package>/.lake/build/lib/lean/...)
  c-files.sha256          the generated C files, paths in the staging layout
                          (<package>/<module path>.c)
  toolchain-libs.sha256   the linked toolchain files, paths from the toolchain directory
  compile-command.txt     the compile command, one argument per line, with the
                          placeholders $LEAN_PREFIX, $SRC and $OUT
  link-command.txt        the link command, one argument per line ($LEAN_PREFIX, $OUT, @$RSP)
  link-args.txt           the response-file arguments after the objects, one per line
  link-order.txt          the C files in link order, one per line (object = <path>.o)

Usage: python3 verification_files.py MANIFEST OUTDIR
"""
import hashlib
import json
import sys
from pathlib import Path

HEX64 = set('0123456789abcdef')


def safe(text, what):
    if not text or '\n' in text or '\r' in text or '\\' in text or text != text.strip():
        raise SystemExit(f'verification_files: unsupported {what}: {text!r}')
    return text


def digest(d):
    if len(d) != 64 or not set(d) <= HEX64:
        raise SystemExit(f'verification_files: invalid digest {d!r}')
    return d


def sums(pairs):
    return ''.join(f'{digest(d)}  {safe(p, "path")}\n' for p, d in sorted(pairs))


def lines(items, what):
    return ''.join(f'{safe(x, what)}\n' for x in items)


def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    manifest_path, out = Path(sys.argv[1]), Path(sys.argv[2])
    if not out.is_dir():
        raise SystemExit(f'verification_files: {out} is not a directory')
    raw = manifest_path.read_bytes()
    m = json.loads(raw)
    a = m['artifacts']
    info = [('release', m['release']), ('commit', m['dovetail_commit']), ('toolchain', m['toolchain']),
            ('lean_githash', m['lean_githash']), ('executable_sha256', m['executable_sha256']),
            ('lean_source_sha256', m['lean_source_sha256']), ('generated_c_sha256', m['generated_c_sha256']),
            ('release_manifest_sha256', hashlib.sha256(raw).hexdigest())]
    deps = []
    for logical, d in a['dependency_artifacts'].items():
        package, rel = logical.split('/', 1)
        deps.append((f'.lake/packages/{package}/.lake/build/lib/lean/{rel}', d))
    libs = []
    for key, d in a['toolchain_libs'].items():
        if not key.startswith('$LEAN_PREFIX/'):
            raise SystemExit(f'verification_files: unexpected toolchain library path {key!r}')
        libs.append((key[len('$LEAN_PREFIX/'):], d))
    files = {
        'release-info.txt': ''.join(f'{k} {safe(str(v), k)}\n' for k, v in info),
        'sources.sha256': sums((e['path'], e['sha256']) for e in m['source_files']),
        'executable-files.txt': lines(m['executable_source_files'], 'path'),
        'dependencies.sha256': sums(deps),
        'c-files.sha256': sums((e['path'], e['sha256']) for e in a['c_files']),
        'toolchain-libs.sha256': sums(libs),
        'compile-command.txt': lines(a['compile_command'], 'argument'),
        'link-command.txt': lines(a['link_command'], 'argument'),
        'link-args.txt': lines(a['link_args'], 'argument'),
        'link-order.txt': lines(a['link_order'], 'path'),
    }
    for name, text in files.items():
        with open(out / name, 'x') as f:      # never overwrite
            f.write(text)
    print(f'verification files: {len(files)} written to {out}')


if __name__ == '__main__':
    main()
