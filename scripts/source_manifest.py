#!/usr/bin/env python3
"""Check or regenerate the complete tracked-source checksum manifest; no Lean."""
import argparse
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'source-manifest.sha256', 'review/build-output.txt', 'review/audit-output.txt',
            'review/catalog-output.txt', 'review/protocol-output.json'}


def contents():
    paths = subprocess.check_output(['git', 'ls-files', '-z'], cwd=ROOT).decode().split('\0')
    return ''.join(f'{hashlib.sha256((ROOT / path).read_bytes()).hexdigest()}  {path}\n'
                   for path in sorted(set(filter(None, paths)) - EXCLUDED))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--write', action='store_true', help='regenerate after staging intended new files')
    group.add_argument('--check', action='store_true', help='check contents and inventory (default)')
    args = parser.parse_args()
    expected = contents()
    path = ROOT / 'source-manifest.sha256'
    if args.write:
        path.write_text(expected)
    elif not path.exists() or path.read_text() != expected:
        raise SystemExit('Source checksum or tracked inventory differs; stage intended files, then run '
                         'python3 scripts/source_manifest.py --write')
    print('Source checksum manifest: complete tracked inventory matches')


if __name__ == '__main__':
    main()
