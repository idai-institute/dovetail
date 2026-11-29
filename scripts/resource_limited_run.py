#!/usr/bin/env python3
"""Run a build in a memory-limited Linux/systemd cgroup v2 user scope.

Fail closed if systemd cannot create the scope. Never fall back to an
unconstrained build. Limits cover the complete descendant process tree.
Nested invocations reuse a compatible enclosing Dovetail scope. A stricter
nested request fails; set those limits on the outermost invocation.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import uuid


def enclosing_scope(memory_mib, cpu_percent, *, cgroup_file=Path('/proc/self/cgroup'),
                    cgroup_root=Path('/sys/fs/cgroup')):
    """Find and verify an enclosing Dovetail cgroup v2 scope, if present."""
    try:
        entries = cgroup_file.read_text().splitlines()
        entry = next(line[3:] for line in entries if line.startswith('0::'))
    except (OSError, StopIteration) as error:
        raise ValueError('cannot inspect cgroup v2 limits; refusing an unverified scope') from error
    if not entry.startswith('/') or '..' in Path(entry).parts:
        raise ValueError('invalid cgroup v2 path')
    current = cgroup_root / entry.lstrip('/')
    scope = None
    for directory in (current, *current.parents):
        if directory == cgroup_root:
            break
        if re.fullmatch(r'dovetail-build-[0-9a-f]{32}\.scope', directory.name):
            scope = directory
            break
    if scope is None:
        return None
    try:
        memory = int((scope / 'memory.max').read_text().strip())
        swap = (scope / 'memory.swap.max').read_text().strip()
        quota, period = map(int, (scope / 'cpu.max').read_text().split())
    except (OSError, ValueError) as error:
        raise ValueError(f'cannot verify enclosing build scope {scope.name}') from error
    if (memory < 0 or quota <= 0 or period <= 0 or swap != '0'
            or memory > memory_mib * 1024 * 1024 or quota * 100 > cpu_percent * period):
        raise ValueError(f'enclosing build scope {scope.name} does not satisfy the requested limits; '
                         'configure the outermost invocation')
    return scope.name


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
    try:
        enclosing = enclosing_scope(args.memory_mib, args.cpu_percent)
    except ValueError as error:
        parser.error(str(error))
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    print(f'Build limits: {args.memory_mib} MiB total, no swap, '
          f'{args.cpu_percent}% CPU; LEAN_NUM_THREADS=1', file=sys.stderr, flush=True)
    if enclosing:
        print(f'Reusing build scope: {enclosing}', file=sys.stderr, flush=True)
        result = subprocess.call(command, env=env)
    else:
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
