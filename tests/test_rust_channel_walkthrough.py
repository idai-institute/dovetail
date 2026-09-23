"""Executable companion to docs/RUST_CHANNEL_MACHINE.md.

Set DOVETAIL_RUST_LEAN=1 to check the accompanying universal Lean claims.
On the shared development host, run that mode through resource_limited_run.py.
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('runner', ROOT / 'scripts/run_rust_machine.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class ChannelWalkthroughTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix='dovetail-channel-walkthrough-')
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.out = Path(cls.tmp.name) / 'checked'
        mode = 'check' if os.environ.get('DOVETAIL_RUST_LEAN') == '1' else 'build'
        command = [sys.executable, str(ROOT / 'scripts/rust_machine.py'), mode,
                   str(ROOT / 'rust/examples/receive_increment.rs'), '--out', str(cls.out)]
        if mode == 'check':
            command += ['--claims', str(ROOT / 'rust/examples/receive_increment-claims.json')]
        result = subprocess.run(command, text=True, capture_output=True, timeout=300)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)

    def test_two_real_nodes_over_pipes_and_tcp(self):
        for tcp in (False, True):
            for value, status in [(0, {'kind': 'returned', 'value': 1}),
                                  (41, {'kind': 'returned', 'value': 42}),
                                  (2**64 - 1, {'kind': 'fault', 'code': 1})]:
                with self.subTest(tcp=tcp, value=value):
                    environment = json.loads((ROOT / 'rust/examples/receive_increment.json').read_text())
                    environment['nodes'][1]['args'] = [value]
                    report = runner.run(self.out / 'node', environment, tcp=tcp, timeout=3)
                    completions = {e['node']: e['status'] for e in report['events']
                                   if e['kind'] == 'complete' and e['task'] == 0}
                    self.assertEqual(completions, {0: status, 1: {'kind': 'returned', 'value': 0}})
                    self.assertEqual(len(report['faults']), int(value == 2**64 - 1))

    def test_environment_can_deny_or_withhold_delivery(self):
        environment = {'nodes': [{'entry': 'increment', 'args': []}], 'channels': {}}
        report = runner.run(self.out / 'node', environment, timeout=3)
        self.assertEqual(report['faults'][0]['status'], {'kind': 'fault', 'code': 6})
        environment['channels'] = {'0': {'senders': [], 'receivers': [0], 'capacity': 1}}
        with self.assertRaises(TimeoutError):
            runner.run(self.out / 'node', environment, timeout=.2)

    def test_native_waiting_and_cancel_trace(self):
        def step(state, input):
            result = subprocess.run([self.out / 'node', '--step'],
                                    input=json.dumps({'function': 0, 'state': state, 'input': input}),
                                    text=True, capture_output=True, check=True, timeout=3)
            return json.loads(result.stdout)

        state = {'pc': 0, 'registers': [0, 0], 'status': {'kind': 'running'},
                 'cancel_requested': False}
        waiting = step(state, {'kind': 'tick'})
        self.assertEqual(waiting['status']['request'], {'effect': 5, 'arguments': [0]})
        self.assertEqual(step(waiting, {'kind': 'tick'}), waiting)
        cancelled = step(waiting, {'kind': 'cancel'})
        self.assertEqual(cancelled['status'], {'kind': 'cancelled'})
        self.assertEqual(step(cancelled, {'kind': 'reply', 'value': 41}), cancelled)
        state = step(waiting, {'kind': 'reply', 'value': 41})
        state = step(step(state, {'kind': 'tick'}), {'kind': 'tick'})
        self.assertEqual(state['status'], {'kind': 'returned', 'value': 42})

    @unittest.skipUnless(os.environ.get('DOVETAIL_RUST_LEAN') == '1', 'enable Lean claims explicitly')
    def test_lean_claims_and_audit(self):
        report = json.loads((self.out / 'report.json').read_text())
        self.assertEqual(report['status'], 'proved')
        self.assertEqual(report['audit']['status'], 'accepted')
        self.assertEqual(report['structured_source_lowering'], 'proved')
        self.assertEqual(report['machine_execution_correspondence'], 'proved')
        self.assertEqual({c['name']: c['status'] for c in report['claims']},
                         {'receive-and-increment': 'proved', 'overflow-fault': 'proved'})


if __name__ == '__main__':
    unittest.main()
