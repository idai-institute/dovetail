#!/usr/bin/env python3
"""Kernel-replay every production Dovetail module in a separate process.

Lake's selected environment is resolved once before replay, releasing the Lake
process so it does not compete with each checker for the memory budget.

Modules are independent, so several replay processes run at once. The number of
parallel jobs is chosen from this machine: usable CPUs and available memory,
both capped by any enclosing cgroup (for example the systemd scope created by
resource_limited_run.py, whose 2 GiB budget yields one job). `--jobs N` or the
environment variable DOVETAIL_REPLAY_JOBS overrides the choice. Results are
reported in module order whatever the parallelism, so the log is identical.

On the shared Linux host, invoke this script through resource_limited_run.py.
Children inherit that process-tree limit; CI needs no nested systemd user scope.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import math
import os
from pathlib import Path
import subprocess
import sys

from lean_run import lake_environment

ROOT = Path(__file__).resolve().parents[1]

# keep: Memory model of one replay process, measured on Linux with Lean v4.34.1. Each
# process maps the imported .olean files (about 3 GiB, page cache shared by all
# replay processes, counted once) and allocates its own kernel state (at most
# about 1 GiB). Jobs = (available - shared) / per-job, at least one.
SHARED_MIB = 3072
PER_JOB_MIB = 1280


def _cgroup_dirs():
    """Directories of this process's cgroup v2 and its ancestors, innermost first."""
    try:
        lines = Path('/proc/self/cgroup').read_text().splitlines()
    except OSError:
        return []
    for line in lines:
        if line.startswith('0::'):
            current = Path('/sys/fs/cgroup') / line[3:].lstrip('/')
            dirs = []
            while True:
                dirs.append(current)
                if current == Path('/sys/fs/cgroup'):
                    return dirs
                current = current.parent
    return []


def _read(path):
    try:
        return path.read_text().strip()
    except OSError:
        return None


def usable_cpus():
    """CPUs this process may run on, reduced by any cgroup CPU quota."""
    try:
        cpus = len(os.sched_getaffinity(0))
    except AttributeError:
        cpus = os.cpu_count() or 1
    for directory in _cgroup_dirs():
        quota = _read(directory / 'cpu.max')
        if quota and not quota.startswith('max'):
            limit, period = quota.split()[:2]
            cpus = min(cpus, max(1, math.ceil(int(limit) / int(period))))
    return max(1, cpus)


def available_memory_mib():
    """Memory available to new processes in MiB, or None when it cannot be read.

    The minimum of the kernel's MemAvailable estimate and the headroom
    (memory.max - memory.current) of every enclosing cgroup with a limit."""
    available = None
    meminfo = _read(Path('/proc/meminfo'))
    if meminfo:
        for line in meminfo.splitlines():
            if line.startswith('MemAvailable:'):
                available = int(line.split()[1]) // 1024
    for directory in _cgroup_dirs():
        limit = _read(directory / 'memory.max')
        current = _read(directory / 'memory.current')
        if limit and limit != 'max' and current:
            headroom = (int(limit) - int(current)) // (1024 * 1024)
            available = headroom if available is None else min(available, headroom)
    return available


def choose_jobs(cpus, memory_mib, modules):
    """Parallel replay jobs for `cpus` CPUs and `memory_mib` available memory.

    Unknown memory means one job: never guess upwards."""
    if memory_mib is None:
        return 1
    by_memory = (memory_mib - SHARED_MIB) // PER_JOB_MIB
    return max(1, min(cpus, by_memory, modules))


def replay(module, environment):
    command = [str(ROOT / ".lake/build/bin/dovetail-audit"), "--module", module]
    return subprocess.run(command, cwd=ROOT, text=True, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--jobs', type=int,
                        help='parallel replay processes (default: chosen from this machine)')
    args = parser.parse_args()
    modules = []
    for line in (ROOT/'Dovetail.lean').read_text().splitlines():
        if line.startswith('import Dovetail.'):
            modules.append(line.removeprefix('import ').strip())
    if len(modules) != len(set(modules)):
        raise SystemExit('Dovetail.lean contains duplicate module imports')

    requested = args.jobs
    if requested is None and os.environ.get('DOVETAIL_REPLAY_JOBS'):
        requested = int(os.environ['DOVETAIL_REPLAY_JOBS'])
    if requested is not None:
        if requested < 1:
            raise SystemExit('--jobs and DOVETAIL_REPLAY_JOBS must be at least 1')
        jobs, reason = requested, 'requested'
    else:
        cpus, memory = usable_cpus(), available_memory_mib()
        jobs = choose_jobs(cpus, memory, len(modules))
        reason = (f'{cpus} usable CPUs, '
                  f"{'unknown' if memory is None else f'{memory} MiB'} memory available")
    print(f'Kernel replay: {jobs} parallel jobs ({reason})', file=sys.stderr, flush=True)

    environment = lake_environment(cwd=ROOT)
    reports = []
    all_roots = set()
    declaration_entries = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(replay, module, environment) for module in modules]
        try:
            for index, (module, future) in enumerate(zip(modules, futures)):
                result = future.result()
                failure, report, roots = None, {}, []
                if result.returncode:
                    failure = result.stderr + result.stdout
                else:
                    try:
                        report = json.loads(result.stdout)
                    except json.JSONDecodeError as error:
                        raise SystemExit(f'Invalid kernel-replay JSON for {module}: {error}') from error
                    if not isinstance(report, dict):
                        raise SystemExit(f'Invalid kernel-replay report for {module}: {report}')
                    roots = report.get('roots')
                    if report.get('status') != 'verified' or report.get('module') != module:
                        failure = f'Invalid kernel-replay report for {module}: {report}'
                    elif not isinstance(roots, list) or report.get('module_roots') != len(roots):
                        failure = f'Invalid root list for {module}: {report}'
                if failure is not None:
                    raise SystemExit(failure)
                reports.append(report)
                all_roots.update(roots)
                declaration_entries += len(roots)
                print(f"Passed kernel replay {index + 1}/{len(modules)}: {module}: "
                      f"{len(roots)} roots, "
                      f"{report['kernel_checked_declarations']} dependency declarations",
                      flush=True)
        except BaseException:
            pool.shutdown(wait=True, cancel_futures=True)
            raise
    print(json.dumps({'status': 'verified', 'modules': len(modules),
        'declaration_entries': declaration_entries,
        'unique_declaration_names': len(all_roots),
        'duplicate_declaration_entries': declaration_entries - len(all_roots),
        'dependency_checks_with_overlap': sum(
            report['kernel_checked_declarations'] for report in reports)}, sort_keys=True))


if __name__ == '__main__':
    main()
