#!/usr/bin/env python3
"""Run a build in a separate, memory-limited Linux systemd user scope.

Fail closed if systemd cannot create the scope. Never fall back to an
unconstrained build. Limits cover the complete descendant process tree.
"""
import argparse
import os
import shutil
import subprocess
import sys
import uuid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--memory-mib', type=int, default=2048)
    parser.add_argument('--cpu-percent', type=int, default=200)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command and command[0] == '--':
        command = command[1:]
    if not command:
        parser.error('provide a command after --')
    if args.memory_mib < 64 or args.cpu_percent < 1:
        parser.error('memory must be at least 64 MiB and CPU quota positive')
    runner = shutil.which('systemd-run')
    if runner is None:
        parser.error('systemd-run is required; refusing an unconstrained run')
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    print(f'Build limits: {args.memory_mib} MiB total, no swap, '
          f'{args.cpu_percent}% CPU; LEAN_NUM_THREADS=1', file=sys.stderr, flush=True)
    result = subprocess.call([
        runner, '--user', '--scope', '--quiet',
        f'--unit=dovetail-build-{uuid.uuid4().hex}',
        '-p', f'MemoryMax={args.memory_mib}M',
        '-p', 'MemorySwapMax=0',
        '-p', f'CPUQuota={args.cpu_percent}%',
        '--', *command,
    ], env=env)
    return result if result >= 0 else 128 - result


if __name__ == '__main__':
    raise SystemExit(main())
