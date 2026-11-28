#!/usr/bin/env python3
"""Build a new downstream package; use resource_limited_run.py on the shared host."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TEMPLATE = ROOT / 'examples/consumer'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--local', action='store_true',
                        help='test this checkout with its installed, pinned dependencies')
    parser.add_argument('--check-only', action='store_true',
                        help='build imports, then check the consumer without retaining the build planner')
    args = parser.parse_args()
    out = args.out.resolve()
    if out.is_relative_to(ROOT):
        parser.error('the consumer directory must be outside the source checkout')
    if out.exists():
        parser.error('the consumer directory must be new')
    config = (TEMPLATE / 'lakefile.toml').read_text()
    overrides = []
    if args.local:
        if (TEMPLATE / 'lean-toolchain').read_bytes() != (ROOT / 'lean-toolchain').read_bytes():
            parser.error('update the consumer toolchain to match the candidate')
        # keep: Local overrides keep the candidate check independent of remote fetches.
        manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
        for package in manifest['packages']:
            path = (ROOT / '.lake/packages' / package['name']).resolve()
            if not path.is_dir():
                parser.error('fetch the checkout dependencies first: ' + package['name'])
            revision = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'],
                                               text=True).strip()
            if revision != package['rev']:
                parser.error('local dependency has a different revision: ' + package['name'])
            overrides.append({'name': package['name'], 'scope': package.get('scope', ''),
                              'type': 'path', 'dir': str(path), 'inherited': True,
                              'configFile': package['configFile'],
                              'manifestFile': package['manifestFile']})
        # keep: Preserve the public template's other package and target settings.
        config = '\n'.join(line for line in config.splitlines()
                           if not line.startswith(('git = ', 'rev = ')))
        config = config.replace('name = "dovetail"',
                                'name = "dovetail"\npath = ' + json.dumps(str(ROOT))) + '\n'
    out.mkdir(parents=True)
    (out / 'lakefile.toml').write_text(config)
    shutil.copyfile(TEMPLATE / 'lean-toolchain', out / 'lean-toolchain')
    shutil.copyfile(ROOT / 'docs/examples/Quota.lean', out / 'Consumer.lean')
    lake = ['lake']
    if args.local:
        manifest['name'] = 'dovetailConsumer'
        manifest['packages'] = [dict(package, inherited=True)
                                for package in manifest['packages']]
        manifest['packages'].append({'name': 'dovetail', 'scope': '', 'type': 'path',
                                     'dir': str(ROOT), 'inherited': False,
                                     'configFile': 'lakefile.lean',
                                     'manifestFile': 'lake-manifest.json'})
        (out / 'lake-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
        override_file = out / 'local-packages.json'
        override_file.write_text(json.dumps({'schemaVersion': '1.2.0', 'packages': overrides},
                                           indent=2) + '\n')
        lake += ['--packages=' + str(override_file)]
    commands = [] if args.local else [[*lake, 'update'], [*lake, 'exe', 'cache', 'get']]
    if args.check_only:
        commands += [[*lake, 'build', 'Dovetail.Protocol.Language'],
                     [*lake, 'env', 'lean', '-o', 'Consumer.olean', 'Consumer.lean']]
    else:
        commands += [[*lake, 'build']]
    for command in commands:
        print('Running:', ' '.join(command), flush=True)
        subprocess.run(command, cwd=out, check=True)
    print('Downstream quota proofs passed:', out)


if __name__ == '__main__':
    main()
