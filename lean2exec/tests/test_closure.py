#!/usr/bin/env python3
"""Reject dependency shadowing of the executable's root module.

Runs Lean; invoke through the repository resource limiter on the shared host.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

PACKAGE = Path(__file__).resolve().parents[1]


def main():
    inherited = subprocess.check_output(
        ['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=PACKAGE, text=True).strip()
    prefix = Path(subprocess.check_output(
        ['lean', '--print-prefix'], cwd=PACKAGE, text=True).strip())
    with tempfile.TemporaryDirectory(prefix='dovetail-shadow-root-') as tmp:
        shadow = Path(tmp)
        for name in ('Main', 'MissingLocalRoot'):
            shutil.copyfile(prefix / 'lib/lean/Init.olean', shadow / f'{name}.olean')
        env = dict(os.environ, LEAN_PATH=str(shadow) + os.pathsep + inherited)
        command = ['lean', '--run', 'scripts/closure.lean']
        result = subprocess.run(command + ['Main'], cwd=PACKAGE, env=env,
                                text=True, capture_output=True, check=True)
        modules = dict(line.split('\t') for line in result.stdout.splitlines())
        expected = PACKAGE / '.lake/build/lib/lean/Main.olean'
        assert Path(modules['Main']).resolve() == expected.resolve(), result.stdout
        assert not any(Path(path).is_relative_to(shadow) for path in modules.values())
        missing = subprocess.run(command + ['MissingLocalRoot'], cwd=PACKAGE, env=env,
                                 text=True, capture_output=True)
        assert missing.returncode != 0, missing.stdout
        assert 'root module must be built in this package' in missing.stderr, missing.stderr
    print('Passed: closure resolves the local executable root and rejects missing roots.')


if __name__ == '__main__':
    main()
