"""Check parallel kernel replay: job choice, in-order reporting and fail-closed errors."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import threading
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('kernel_replay', ROOT / 'scripts/kernel_replay.py')
replay = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(replay)


class ChooseJobsTests(unittest.TestCase):
    def test_limiter_budget_gives_one_job(self):
        self.assertEqual(replay.choose_jobs(2, 2048, 324), 1)

    def test_unknown_memory_gives_one_job(self):
        self.assertEqual(replay.choose_jobs(64, None, 324), 1)

    def test_cpus_bound_when_memory_is_plentiful(self):
        self.assertEqual(replay.choose_jobs(4, 30 * 1024, 324), 4)

    def test_memory_bound_when_cpus_are_plentiful(self):
        memory = replay.SHARED_MIB + 3 * replay.PER_JOB_MIB + replay.PER_JOB_MIB // 2
        self.assertEqual(replay.choose_jobs(64, memory, 324), 3)

    def test_never_more_jobs_than_modules(self):
        self.assertEqual(replay.choose_jobs(64, 1024 * 1024, 5), 5)

    def test_parent_cgroup_limits_override_host_capacity(self):
        inner, parent = Path('/scope'), Path('/parent')
        values = {
            Path('/proc/meminfo'): 'MemAvailable: 33554432 kB\n',
            inner / 'memory.max': 'max',
            inner / 'memory.current': '0',
            parent / 'memory.max': str(2048 * 1024 * 1024),
            parent / 'memory.current': str(256 * 1024 * 1024),
            inner / 'cpu.max': 'max 100000',
            parent / 'cpu.max': '200000 100000',
        }
        with mock.patch.object(replay, '_cgroup_dirs', return_value=[inner, parent]), \
             mock.patch.object(replay, '_read', side_effect=values.get), \
             mock.patch.object(replay.os, 'sched_getaffinity', return_value=set(range(32)), create=True):
            self.assertEqual(replay.available_memory_mib(), 1792)
            self.assertEqual(replay.usable_cpus(), 2)
            self.assertEqual(replay.choose_jobs(replay.usable_cpus(), replay.available_memory_mib(), 324), 1)


class ParallelReplayTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.modules = [f'Dovetail.M{i}' for i in range(8)]
        (self.root / 'Dovetail.lean').write_text(
            ''.join(f'import {m}\n' for m in self.modules))

    def run_main(self, fake, jobs):
        stdout, stderr = io.StringIO(), io.StringIO()
        with mock.patch.object(replay, 'ROOT', self.root), \
             mock.patch.object(replay, 'replay', fake), \
             mock.patch('sys.argv', ['kernel_replay.py', '--jobs', str(jobs)]), \
             contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            try:
                replay.main()
                code = 0
            except SystemExit as exit:
                code = exit.code
        return code, stdout.getvalue(), stderr.getvalue()

    @staticmethod
    def report(module, roots):
        return subprocess.CompletedProcess([], 0, json.dumps({
            'status': 'verified', 'module': module, 'roots': roots,
            'module_roots': len(roots), 'kernel_checked_declarations': 2 * len(roots)}), '')

    def test_reports_in_module_order_when_later_modules_finish_first(self):
        finished = []
        lock = threading.Lock()

        def fake(module):
            index = int(module.removeprefix('Dovetail.M'))
            time.sleep(0.02 * (len(self.modules) - index))
            with lock:
                finished.append(module)
            return self.report(module, [f'{module}.a', f'{module}.b'])

        sequential = self.run_main(fake, 1)
        finished.clear()
        parallel = self.run_main(fake, 4)
        self.assertNotEqual(finished, self.modules)
        self.assertEqual(sequential[0], 0)
        self.assertEqual(parallel[0], 0)
        self.assertEqual(parallel[1], sequential[1])
        lines = parallel[1].splitlines()
        self.assertEqual(lines[0], 'Passed kernel replay 1/8: Dovetail.M0: 2 roots, 4 dependency declarations')
        summary = json.loads(lines[-1])
        self.assertEqual(summary['unique_declaration_names'], 16)
        self.assertIn('4 parallel jobs (requested)', parallel[2])

    def test_failure_fails_closed_and_reports_that_module(self):
        def fake(module):
            if module == 'Dovetail.M3':
                return subprocess.CompletedProcess([], 1, '', 'kernel rejected M3')
            return self.report(module, [f'{module}.a'])

        code, stdout, _ = self.run_main(fake, 4)
        self.assertEqual(code, 'kernel rejected M3')
        self.assertNotIn('Dovetail.M3:', stdout)
        self.assertNotIn('"status": "verified"', stdout)

    def test_malformed_reports_cancel_queued_replays(self):
        for output in ('not JSON', '[]'):
            with self.subTest(output=output):
                started = []

                def fake(module, started=started, output=output):
                    started.append(module)
                    if module == self.modules[0]:
                        return subprocess.CompletedProcess([], 0, output, '')
                    time.sleep(0.05)
                    return self.report(module, [f'{module}.a'])

                code, stdout, _ = self.run_main(fake, 1)
                self.assertIn('Invalid kernel-replay', code)
                self.assertIn(self.modules[0], code)
                self.assertLess(len(started), len(self.modules))
                self.assertNotIn('"status": "verified"', stdout)

    def test_report_for_wrong_module_is_rejected(self):
        def fake(module):
            return self.report('Dovetail.Other', ['x'])

        code, _, _ = self.run_main(fake, 2)
        self.assertIn('Invalid kernel-replay report for Dovetail.M0', code)


if __name__ == '__main__':
    unittest.main()
