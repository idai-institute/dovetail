#!/usr/bin/env python3
"""Nested builds share the enclosing resource budget and never widen it."""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import resource_limited_run as runner


class ResourceLimitTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.scope = self.root / 'user.slice' / ('dovetail-build-' + 'a' * 32 + '.scope')
        self.scope.mkdir(parents=True)
        self.cgroup = self.root / 'process-cgroup'
        self.cgroup.write_text('0::/' + str(self.scope.relative_to(self.root)) + '/child\n')
        self.limits()

    def limits(self, memory='4294967296', swap='0', cpu='200000 100000'):
        for name, value in [('memory.max', memory), ('memory.swap.max', swap), ('cpu.max', cpu)]:
            (self.scope / name).write_text(value + '\n')

    def enclosing(self, memory=4096, cpu=200):
        return runner.enclosing_scope(memory, cpu, cgroup_file=self.cgroup, cgroup_root=self.root)

    def test_reuses_ancestor_scope_with_sufficient_limits(self):
        self.assertEqual(self.enclosing(), self.scope.name)
        self.limits(memory='2147483648', cpu='100000 100000')
        self.assertEqual(self.enclosing(), self.scope.name)

    def test_stricter_nested_requests_fail(self):
        for memory, cpu in [(2048, 200), (4096, 100)]:
            with self.subTest(memory=memory, cpu=cpu):
                with self.assertRaisesRegex(ValueError, 'outermost invocation'):
                    self.enclosing(memory, cpu)

    def test_missing_unlimited_and_invalid_limits_fail_closed(self):
        for changes in [{'memory': 'max'}, {'cpu': 'max 100000'}, {'cpu': '0 100000'},
                        {'cpu': '200000 0'}, {'swap': 'max'}, {'swap': '1'}]:
            with self.subTest(changes=changes):
                self.limits(**changes)
                with self.assertRaises(ValueError):
                    self.enclosing()
        self.limits()
        (self.scope / 'memory.max').unlink()
        with self.assertRaisesRegex(ValueError, 'cannot verify'):
            self.enclosing()

    def test_unrelated_scope_needs_a_new_limiter(self):
        self.cgroup.write_text('0::/user.slice/editor.scope\n')
        self.assertIsNone(self.enclosing())

    def test_missing_hierarchy_and_invalid_paths_fail_closed(self):
        for value in ['', '1:memory:/user.slice\n', '0::relative\n', '0::/../escape\n']:
            with self.subTest(value=value):
                self.cgroup.write_text(value)
                with self.assertRaises(ValueError):
                    self.enclosing()

    def invoke(self, scope, result=0):
        with patch.object(sys, 'argv', ['runner', '--memory-mib', '4096', '--', 'child', 'argument']), \
                patch.object(runner.shutil, 'which', return_value='/usr/bin/systemd-run'), \
                patch.object(runner, 'enclosing_scope', return_value=scope), \
                patch.object(runner.subprocess, 'call', return_value=result) as call, \
                contextlib.redirect_stderr(io.StringIO()):
            status = runner.main()
        return status, call.call_args

    def test_nested_command_stays_in_scope_and_propagates_failure(self):
        status, call = self.invoke(self.scope.name, -9)
        self.assertEqual(status, 137)
        self.assertEqual(call.args[0], ['child', 'argument'])
        self.assertEqual(call.kwargs['env']['LEAN_NUM_THREADS'], '1')

    def test_outer_command_creates_a_bounded_scope(self):
        status, call = self.invoke(None)
        self.assertEqual(status, 0)
        self.assertEqual(call.args[0][0], '/usr/bin/systemd-run')
        self.assertIn('MemoryMax=4096M', call.args[0])
        self.assertIn('MemorySwapMax=0', call.args[0])
        self.assertIn('CPUQuota=200%', call.args[0])
        self.assertEqual(call.args[0][-3:], ['--', 'child', 'argument'])

    def test_unverified_scope_never_launches_a_command(self):
        with patch.object(sys, 'argv', ['runner', '--', 'child']), \
                patch.object(runner.shutil, 'which', return_value='/usr/bin/systemd-run'), \
                patch.object(runner, 'enclosing_scope', side_effect=ValueError('cannot verify scope')), \
                patch.object(runner.subprocess, 'call') as call, \
                contextlib.redirect_stderr(io.StringIO()), \
                self.assertRaises(SystemExit) as error:
            runner.main()
        self.assertEqual(error.exception.code, 2)
        call.assert_not_called()


if __name__ == '__main__':
    unittest.main()
